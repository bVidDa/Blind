"""Shared lexer and source diagnostics for `.xd` trees, programs, and scripts."""

from __future__ import annotations

import re
from dataclasses import dataclass
from functools import lru_cache

BASE64_ALPHABET = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ$abcdefghijklmnopqrstuvwxyz_"
_NAME_CHARS = re.escape(BASE64_ALPHABET)
_NAME_SET = frozenset(BASE64_ALPHABET)
_FAST_TOKEN = re.compile(rf'"[^"\r\n]*"|[{_NAME_CHARS}]+|\#[^\r\n]*|\r\n|[\r\n]|\S')


def is_name(text: str) -> bool:
    return bool(text) and _NAME_SET.issuperset(text)


def is_program_name(text: str) -> bool:
    return len(text) >= 2 and text[0] == "$" and _NAME_SET.issuperset(text)


@dataclass(frozen=True, slots=True)
class Token:
    text: str
    line: int
    column: int
    source_name: str | None = None

    @property
    def location(self) -> str:
        coordinates = f"{self.line}:{self.column}"
        return f"{self.source_name}:{coordinates}" if self.source_name is not None else coordinates


class CompileError(ValueError):
    def __init__(self, message: str, token: Token) -> None:
        self.message = message
        self.line, self.column = token.line, token.column
        self.source_name = token.source_name
        super().__init__(f"{token.location}: {message}")


def _scan_tokens(source: str, source_name: str | None) -> tuple[Token, ...]:
    tokens: list[Token] = []
    append = tokens.append
    line = 1
    line_start = 0
    token_cls = Token
    for match in _FAST_TOKEN.finditer(source):
        text = match[0]
        ch = text[0]
        if ch in "\r\n":
            line += 1
            line_start = match.end()
        elif ch != "#":
            append(token_cls(text, line, match.start() - line_start + 1, source_name))
    append(token_cls("", line, len(source) - line_start + 1, source_name))
    return tuple(tokens)


@lru_cache(maxsize=64)
def _scan_cached(source: str, source_name: str | None) -> tuple[Token, ...]:
    return _scan_tokens(source, source_name)


class Tokens:
    __slots__ = ("_tokens", "_last", "_pos", "previous")

    def __init__(self, source: str, source_name: str | None = None) -> None:
        self._tokens = (
            _scan_cached(source, source_name)
            if len(source) <= 65536
            else _scan_tokens(source, source_name)
        )
        self._last = len(self._tokens) - 1
        self._pos = 0
        self.previous: Token | None = None

    def peek(self, ahead: int = 0) -> Token:
        idx = self._pos + ahead
        return self._tokens[idx if idx < self._last else self._last]

    def take(self) -> Token:
        pos = self._pos
        token = self._tokens[pos]
        if pos < self._last:
            self.previous = token
            self._pos = pos + 1
        return token

    def accept(self, text: str) -> Token | None:
        pos = self._pos
        token = self._tokens[pos]
        if token.text == text:
            if pos < self._last:
                self.previous = token
                self._pos = pos + 1
            return token
        return None

    def expect(self, text: str) -> Token:
        pos = self._pos
        token = self._tokens[pos]
        if token.text == text:
            if pos < self._last:
                self.previous = token
                self._pos = pos + 1
            return token
        expected = repr(text) if text else "end of input"
        raise CompileError(f"expected {expected}", token)
