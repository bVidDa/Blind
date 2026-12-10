"""Exact decimal conversion without altering Python's process-wide int_max_str_digits."""

import sys


def _chunk_digits() -> int:
    getter = getattr(sys, "get_int_max_str_digits", None)
    return min(4000, getter() or 4000) if getter is not None else 4000


def is_decimal(text: str) -> bool:
    return text.isascii() and text.isdecimal()


def parse_decimal(text: str) -> int:
    if not is_decimal(text):
        raise ValueError("expected a nonnegative decimal integer")
    try:
        return int(text)
    except ValueError:
        width = _chunk_digits()

    text = text.lstrip("0")
    if not text:
        return 0
    powers: dict[int, int] = {}

    def read(start: int, end: int) -> int:
        size = end - start
        if size <= width:
            return int(text[start:end])
        right = (size // width // 2 or 1) * width
        split = end - right
        power = powers.get(right)
        if power is None:
            powers[right] = power = 10**right
        return read(start, split) * power + read(split, end)

    return read(0, len(text))


def format_decimal(value: int) -> str:
    if type(value) is not int or value < 0:
        raise ValueError("expected a nonnegative integer")
    try:
        return str(value)
    except ValueError:
        width = _chunk_digits()

    powers = [10**width]
    while powers[-1] <= value:
        powers.append(powers[-1] * powers[-1])
    output: list[str] = []

    def write(part: int, level: int, padded: bool) -> None:
        if not level:
            digits = str(part)
            output.append(digits.zfill(width) if padded else digits)
            return
        left, right = divmod(part, powers[level - 1])
        if left or padded:
            write(left, level - 1, padded)
        write(right, level - 1, bool(left or padded))

    write(value, len(powers) - 1, False)
    return "".join(output)
