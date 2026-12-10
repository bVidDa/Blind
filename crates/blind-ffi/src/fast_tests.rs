use super::*;
use crate::{
    blind_free_cstr, blind_pool_analyze, blind_pool_analyze_u64, blind_pool_free, blind_pool_new,
    BlindProgramMetaC,
};
use std::ffi::CString;

fn encode_req(steps: &Nat, vals: &[Nat]) -> Vec<u8> {
    let mut req = Vec::new();
    push_nat(&mut req, steps);
    req.extend_from_slice(&(vals.len() as u32).to_le_bytes());
    for v in vals {
        push_nat(&mut req, v);
    }
    req
}

type DecodedResp = Result<(u8, bool, Nat, Option<Nat>, Vec<Nat>), (u8, String)>;

fn decode_resp(buf: &[u8]) -> DecodedResp {
    let ok = buf[0];
    let kind = buf[1];
    let terminated = buf[2] != 0;
    let mut pos = 3usize;
    if ok == 0 {
        let len = read_u32(buf, &mut pos).unwrap() as usize;
        let msg = String::from_utf8_lossy(&buf[pos..pos + len]).into_owned();
        return Err((kind, msg));
    }
    let steps = read_nat(buf, &mut pos).unwrap();
    let fz_len = read_u32(buf, &mut pos).unwrap() as usize;
    let fz = if kind == 2 {
        assert_eq!(fz_len, 0);
        None
    } else {
        let n = Nat::from_le_bytes(&buf[pos..pos + fz_len]);
        pos += fz_len;
        Some(n)
    };
    let width = read_u32(buf, &mut pos).unwrap() as usize;
    let mut vals = Vec::with_capacity(width);
    for _ in 0..width {
        vals.push(read_nat(buf, &mut pos).unwrap());
    }
    assert_eq!(pos, buf.len());
    Ok((kind, terminated, steps, fz, vals))
}

#[test]
fn bin_eval_bigint_roundtrip_and_errors() {
    unsafe {
        // Doubling loop: (0 -> 1, 2), (1 -> 0), (2 -> 0) => x0' = 2*x0
        let tree = CString::new("[[[0],[],[1,2]],[[1],[],[0]],[[2],[],[0]]]").unwrap();
        let lim = CString::new("null").unwrap();
        let enc = crate::blind_encode_json(tree.as_ptr(), lim.as_ptr());
        let enc_s = std::ffi::CStr::from_ptr(enc).to_str().unwrap().to_owned();
        crate::blind_free_cstr(enc);
        let enc_v: serde_json::Value = serde_json::from_str(&enc_s).unwrap();
        let pid_c = CString::new(enc_v["pid"].as_str().unwrap()).unwrap();

        let pool = blind_pool_new(0, 4096);
        let an_ptr = blind_pool_analyze(pool, pid_c.as_ptr(), lim.as_ptr(), -1);
        let an_s = std::ffi::CStr::from_ptr(an_ptr)
            .to_str()
            .unwrap()
            .to_owned();
        crate::blind_free_cstr(an_ptr);
        let an_v: serde_json::Value = serde_json::from_str(&an_s).unwrap();
        let prog_id = an_v["program_id"].as_u64().unwrap();

        let req = encode_req(&Nat::from_u64(100), &[Nat::ONE, Nat::ZERO, Nat::ZERO]);
        let mut out_len = 0usize;
        let resp_ptr =
            blind_pool_evaluate_bin(pool, prog_id, req.as_ptr(), req.len(), 0, &mut out_len);
        let slice = core::slice::from_raw_parts(resp_ptr, out_len);
        let (kind, term, steps, fz, vals) = decode_resp(slice).unwrap();
        blind_free_bytes(resp_ptr, out_len);
        assert_eq!(kind, 2); // Never
        assert!(!term);
        assert_eq!(steps, Nat::from_u64(100));
        assert_eq!(fz, None);
        assert_eq!(vals[0], Nat::from_u128(1u128 << 100));

        // Budget failure returns ok=0, kind=ERR_KIND_BUDGET
        let big_req = encode_req(&Nat::from_u64(5000), &[Nat::ONE, Nat::ZERO, Nat::ZERO]);
        let err_ptr = blind_pool_evaluate_bin(
            pool,
            prog_id,
            big_req.as_ptr(),
            big_req.len(),
            -1,
            &mut out_len,
        );
        let err_slice = core::slice::from_raw_parts(err_ptr, out_len);
        let (ekind, emsg) = decode_resp(err_slice).unwrap_err();
        blind_free_bytes(err_ptr, out_len);
        assert_eq!(ekind, ERR_KIND_BUDGET);
        assert!(!emsg.is_empty());

        // Unknown program returns ERR_KIND_BAD_ARGS
        let bad_ptr = blind_pool_evaluate_bin(pool, 999, req.as_ptr(), req.len(), -1, &mut out_len);
        let bad_slice = core::slice::from_raw_parts(bad_ptr, out_len);
        let (bkind, _) = decode_resp(bad_slice).unwrap_err();
        blind_free_bytes(bad_ptr, out_len);
        assert_eq!(bkind, ERR_KIND_BAD_ARGS);

        blind_pool_free(pool);
    }
}

#[test]
fn first_zero_bin_direct_stop_dag_1633_and_fast_paths() {
    unsafe {
        // Tight 80-bit budget proves first_zero_until bypasses dead-branch state overflow!
        let pool = blind_pool_new(0, 80);
        let lim = CString::new("null").unwrap();
        let pid_c = CString::new("1633003711143709914739201").unwrap();
        let an_ptr = blind_pool_analyze(pool, pid_c.as_ptr(), lim.as_ptr(), -1);
        let an_s = std::ffi::CStr::from_ptr(an_ptr)
            .to_str()
            .unwrap()
            .to_owned();
        blind_free_cstr(an_ptr);
        let an_v: serde_json::Value = serde_json::from_str(&an_s).unwrap();
        let prog_id = an_v["program_id"].as_u64().unwrap();

        let steps_2p96 = Nat::from_u128(1u128 << 96);
        let init: Vec<Nat> = [64u64, 0, 1, 0, 0, 0, 1, 0, 0, 0]
            .into_iter()
            .map(Nat::from_u64)
            .collect();
        let req = encode_req(&steps_2p96, &init);
        let (mut status, mut step, mut out_len) = (-99i32, 99u64, 99usize);
        let ptr = blind_pool_first_zero_bin(
            pool,
            prog_id,
            req.as_ptr(),
            req.len(),
            2,
            &mut status,
            &mut step,
            &mut out_len,
        );
        assert!(ptr.is_null(), "Found(1) must use zero-alloc null fast path");
        assert_eq!((status, step, out_len), (STOP_STATUS_FOUND, 1, 0));

        // PID 7 Found(1) and Never fast paths
        let mut meta = BlindProgramMetaC {
            program_id: 0,
            ir_hash_lo: 0,
            ir_hash_hi: 0,
            width: 0,
            depth: 0,
            flags: 0,
        };
        assert_eq!(
            blind_pool_analyze_u64(pool, 7, -1, -1, -1, -1, -1, &mut meta),
            0
        );
        let req7 = encode_req(&Nat::from_u64(5), &[Nat::from_u64(3), Nat::from_u64(4)]);
        let p7 = blind_pool_first_zero_bin(
            pool,
            meta.program_id,
            req7.as_ptr(),
            req7.len(),
            0,
            &mut status,
            &mut step,
            &mut out_len,
        );
        assert!(p7.is_null());
        assert_eq!((status, step, out_len), (STOP_STATUS_FOUND, 1, 0));

        let p7_never = blind_pool_first_zero_bin(
            pool,
            meta.program_id,
            req7.as_ptr(),
            req7.len(),
            1,
            &mut status,
            &mut step,
            &mut out_len,
        );
        assert!(p7_never.is_null());
        assert_eq!((status, step, out_len), (STOP_STATUS_NEVER, 0, 0));

        // Out-of-range stop_var returns error frame
        let perr = blind_pool_first_zero_bin(
            pool,
            meta.program_id,
            req7.as_ptr(),
            req7.len(),
            9,
            &mut status,
            &mut step,
            &mut out_len,
        );
        assert!(!perr.is_null());
        assert_eq!(status, STOP_STATUS_ERROR);
        let err_slice = core::slice::from_raw_parts(perr, out_len);
        assert_eq!((err_slice[0], err_slice[1]), (0, ERR_KIND_INVALID_INPUT));
        blind_free_bytes(perr, out_len);

        blind_pool_free(pool);
    }
}

#[test]
fn batch_u64_evaluates_and_marks_overflow_per_item() {
    unsafe {
        let pool = blind_pool_new(0, 0);
        let mut meta = BlindProgramMetaC {
            program_id: 0,
            ir_hash_lo: 0,
            ir_hash_hi: 0,
            width: 0,
            depth: 0,
            flags: 0,
        };
        assert_eq!(
            blind_pool_analyze_u64(pool, 7, -1, -1, -1, -1, -1, &mut meta),
            0
        );
        let inputs = [3u64, 4, 0, 5, 10, 1];
        let steps = [1u64, 5, 10];
        let stop_vars = [0i64, 0, -1];
        let mut out_vals = [0u64; 6];
        let mut out_steps = [0u64; 3];
        let mut out_status = [0i32; 3];
        let mut out_fz = [0u64; 3];
        let rc = blind_pool_evaluate_batch_u64(
            pool,
            meta.program_id,
            3,
            inputs.as_ptr(),
            2,
            steps.as_ptr(),
            stop_vars.as_ptr(),
            out_vals.as_mut_ptr(),
            out_steps.as_mut_ptr(),
            out_status.as_mut_ptr(),
            out_fz.as_mut_ptr(),
        );
        assert_eq!(rc, 0);
        assert_eq!(out_vals, [0, 7, 0, 5, 0, 11]);
        assert_eq!(out_steps, [1, 0, 10]);
        assert_eq!(out_status, [0, 0, 2]);
        assert_eq!(out_fz, [1, 0, 0]);

        // Overflow on item 1 using doubling PID
        let tree = CString::new("[[[0],[],[1,2]],[[1],[],[0]],[[2],[],[0]]]").unwrap();
        let lim = CString::new("null").unwrap();
        let enc = crate::blind_encode_json(tree.as_ptr(), lim.as_ptr());
        let enc_s = std::ffi::CStr::from_ptr(enc).to_str().unwrap().to_owned();
        crate::blind_free_cstr(enc);
        let enc_v: serde_json::Value = serde_json::from_str(&enc_s).unwrap();
        let pid_c = CString::new(enc_v["pid"].as_str().unwrap()).unwrap();
        let an_ptr = blind_pool_analyze(pool, pid_c.as_ptr(), lim.as_ptr(), -1);
        let an_s = std::ffi::CStr::from_ptr(an_ptr)
            .to_str()
            .unwrap()
            .to_owned();
        crate::blind_free_cstr(an_ptr);
        let an_v: serde_json::Value = serde_json::from_str(&an_s).unwrap();
        let d_id = an_v["program_id"].as_u64().unwrap();

        let b_in = [1u64, 0, 0, 1, 0, 0];
        let b_st = [5u64, 70];
        let mut b_out = [0u64; 6];
        let mut b_steps = [0u64; 2];
        let mut b_stat = [0i32; 2];
        let mut b_fz = [0u64; 2];
        let rc2 = blind_pool_evaluate_batch_u64(
            pool,
            d_id,
            2,
            b_in.as_ptr(),
            3,
            b_st.as_ptr(),
            core::ptr::null(),
            b_out.as_mut_ptr(),
            b_steps.as_mut_ptr(),
            b_stat.as_mut_ptr(),
            b_fz.as_mut_ptr(),
        );
        assert_eq!(rc2, 1);
        assert_eq!(b_stat, [STOP_STATUS_NEVER, STOP_STATUS_OVERFLOW]);
        assert_eq!(b_out[0], 32);
        blind_pool_free(pool);
    }
}

#[test]
fn disk_save_ex_and_load_selected_roundtrip() {
    use std::ffi::CStr;
    use std::time::{SystemTime, UNIX_EPOCH};

    let stamp = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let path = std::env::temp_dir().join(format!("blind_fast_sel_{stamp}.sqlite"));
    let c_path = CString::new(path.to_str().unwrap()).unwrap();

    unsafe {
        let p1 = blind_pool_new(0, 0);
        let mut meta = BlindProgramMetaC {
            program_id: 0,
            ir_hash_lo: 0,
            ir_hash_hi: 0,
            width: 0,
            depth: 0,
            flags: 0,
        };
        assert_eq!(
            blind_pool_analyze_u64(p1, 7, -1, -1, -1, -1, -1, &mut meta),
            0
        );
        let id7 = meta.program_id;
        let mut out_v = [0u64; 2];
        let mut out_s = 0u64;
        let mut out_st = 0i32;
        let mut out_fz = 0u64;
        assert_eq!(
            crate::blind_pool_evaluate_u64(
                p1,
                id7,
                [3u64, 4].as_ptr(),
                2,
                10,
                0,
                out_v.as_mut_ptr(),
                &mut out_s,
                &mut out_st,
                &mut out_fz,
            ),
            0
        );

        assert_eq!(
            blind_pool_analyze_u64(p1, 1771, 0, -1, -1, -1, -1, &mut meta),
            0
        );
        assert_eq!(
            blind_pool_analyze_u64(p1, 415, -1, -1, -1, -1, -1, &mut meta),
            0
        );

        let save_ptr = blind_pool_save_disk_ex(p1, c_path.as_ptr(), 1);
        let save_s = CStr::from_ptr(save_ptr).to_str().unwrap().to_owned();
        blind_free_cstr(save_ptr);
        let save_v: serde_json::Value = serde_json::from_str(&save_s).unwrap();
        assert_eq!(save_v["ok"], true);
        assert_eq!(save_v["sync_mode"], "full");
        assert!(save_v["written"].as_u64().unwrap() >= 4);

        // Repeat incremental save_disk_ex writes 0 rows.
        let rep_ptr = blind_pool_save_disk_ex(p1, c_path.as_ptr(), 0);
        let rep_s = CStr::from_ptr(rep_ptr).to_str().unwrap().to_owned();
        blind_free_cstr(rep_ptr);
        let rep_v: serde_json::Value = serde_json::from_str(&rep_s).unwrap();
        assert_eq!(rep_v["written"], 0);
        assert_eq!(rep_v["sync_mode"], "normal");
        blind_pool_free(p1);

        // Selectively load ONLY PID 7 (default limits) and PID 1771 (L0), leaving 415 unhydrated.
        let p2 = blind_pool_new(0, 0);
        let req_c =
            CString::new(r#"[{"pid":"7","limits":null},["1771",{"max_depth":0}]]"#).unwrap();
        let sel_ptr = blind_pool_load_selected_disk(p2, c_path.as_ptr(), req_c.as_ptr());
        let sel_s = CStr::from_ptr(sel_ptr).to_str().unwrap().to_owned();
        blind_free_cstr(sel_ptr);
        let sel_v: serde_json::Value = serde_json::from_str(&sel_s).unwrap();
        assert_eq!(sel_v["ok"], true);
        assert_eq!(sel_v["requested_pids"], 2);
        assert_eq!(sel_v["matched_pids"], 2);
        assert!(sel_v["entries_loaded"].as_u64().unwrap() >= 1);

        assert_eq!(
            blind_pool_analyze_u64(p2, 7, -1, -1, -1, -1, -1, &mut meta),
            0
        );
        assert_eq!(
            crate::blind_pool_evaluate_u64(
                p2,
                meta.program_id,
                [3u64, 4].as_ptr(),
                2,
                10,
                0,
                out_v.as_mut_ptr(),
                &mut out_s,
                &mut out_st,
                &mut out_fz,
            ),
            0
        );
        assert_eq!(out_v, [0, 7]);
        assert_eq!(out_s, 1);

        assert_eq!(
            blind_pool_analyze_u64(p2, 1771, 0, -1, -1, -1, -1, &mut meta),
            0
        );
        let st_before_415 = (&*p2).pool.stats();
        assert_eq!(st_before_415.ir_misses, 0);
        assert_eq!(st_before_415.matrix_misses, 0);
        assert_eq!(st_before_415.support_misses, 0);

        // Unselected PID 415 triggers an IR miss when analyzed.
        assert_eq!(
            blind_pool_analyze_u64(p2, 415, -1, -1, -1, -1, -1, &mut meta),
            0
        );
        assert_eq!((&*p2).pool.stats().ir_misses, 1);

        // Invalid JSON or null pool cleanly returns {"ok":false,...}.
        let bad_req = CString::new("not-json").unwrap();
        let err_ptr = blind_pool_load_selected_disk(p2, c_path.as_ptr(), bad_req.as_ptr());
        let err_s = CStr::from_ptr(err_ptr).to_str().unwrap().to_owned();
        blind_free_cstr(err_ptr);
        assert!(err_s.contains("\"ok\":false"));

        blind_pool_free(p2);
    }

    for ext in ["", "-wal", "-shm"] {
        let _ = std::fs::remove_file(format!("{}{ext}", path.display()));
    }
}

#[test]
fn attach_disk_ex_respects_sync_mode_and_validates_args() {
    use std::time::{SystemTime, UNIX_EPOCH};

    let stamp = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let path = std::env::temp_dir().join(format!("blind_fast_att_ex_{stamp}.sqlite"));
    let c_path = CString::new(path.to_str().unwrap()).unwrap();

    unsafe {
        let p = blind_pool_new(0, 0);
        let mut loaded = 999u64;
        assert_eq!(
            blind_pool_attach_disk_ex(p, c_path.as_ptr(), 2, &mut loaded),
            -1
        );
        assert_eq!(
            blind_pool_attach_disk_ex(p, c_path.as_ptr(), 1, &mut loaded),
            0
        );
        assert_eq!(loaded, 0);
        let store = &(&*p).attached_disk.as_ref().unwrap().1;
        assert_eq!(store.sync_mode().unwrap(), SyncMode::Full);

        let mut meta = BlindProgramMetaC {
            program_id: 0,
            ir_hash_lo: 0,
            ir_hash_hi: 0,
            width: 0,
            depth: 0,
            flags: 0,
        };
        assert_eq!(
            blind_pool_analyze_u64(p, 7, -1, -1, -1, -1, -1, &mut meta),
            0
        );
        let mut written = 0u64;
        assert_eq!(crate::blind_pool_flush_disk(p, &mut written), 0);
        assert!(written >= 2);
        blind_pool_free(p);

        let p2 = blind_pool_new(0, 0);
        assert_eq!(
            blind_pool_attach_disk_ex(p2, c_path.as_ptr(), 0, &mut loaded),
            0
        );
        assert!(loaded >= 2);
        assert_eq!(
            (&*p2)
                .attached_disk
                .as_ref()
                .unwrap()
                .1
                .sync_mode()
                .unwrap(),
            SyncMode::Normal
        );
        blind_pool_free(p2);
    }

    for ext in ["", "-wal", "-shm"] {
        let _ = std::fs::remove_file(format!("{}{ext}", path.display()));
    }
}
