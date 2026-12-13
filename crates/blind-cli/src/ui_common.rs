//! Shared JSON request/response helpers for Blind Studio HTTP endpoints (`ui_studio`, `ui_table`, `ui_lab`).

use serde_json::Value;

pub(crate) fn parse_body_obj(body: &[u8]) -> Result<Value, String> {
    let val: Value =
        serde_json::from_slice(body).map_err(|e| format!("invalid JSON request body: {e}"))?;
    if !val.is_object() {
        return Err("request body must be a JSON object".to_string());
    }
    Ok(val)
}

pub(crate) fn with_ok_true(mut val: Value) -> Result<String, String> {
    if let Value::Object(ref mut map) = val {
        map.insert("ok".to_string(), Value::Bool(true));
        Ok(val.to_string())
    } else {
        Err("internal error: expected JSON object response".to_string())
    }
}
