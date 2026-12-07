"""Item 583 independent, pinned proof probe. No production change is published.
Modes: candidate, floor, strict. All replacements fail closed on stale anchors.
"""
import pathlib, sys, subprocess
p = pathlib.Path("L4YAML/Proofs/Production/StreamAccum.lean")
mode = sys.argv[1]
s = p.read_text()
if mode != "strict":
    assert subprocess.check_output(["git", "hash-object", str(p)], text=True).strip() == "0a8194eaef81229d12306ef6ed4a9279978aceab"
    start = s.index("lemma accum_block_on_pendingBlockContent ")
    stop = s.index("lemma accum_block_on_pendingBlock\n", start)
    section = s[start:stop]
    old = "exact (Classical.em (s_prep.indents = sc.indents)).elim (fun _ => Or.inr trivial)"
    assert section.count(old) == 1
    if mode == "floor":
        new = """exact (Classical.em (s_prep.indents = sc.indents)).elim (fun h_eq => by
                    have h_nk : n ≤ k := by
                      by_cases hz : sp_scan.col = 0
                      · omega
                      · have hf := landing_floor_of_arm h_noflow h_larm hz h_base h_preprocess
                        rw [currentIndent_of_indents_eq h_eq, h_scol] at hf
                        omega
                    exact Or.inr trivial)"""
    elif mode == "candidate":
        # The completed-node carrier accepts SSLComments, not an arbitrary new
        # SBlockIndented. Do not import the pending-node deeper route.
        section = section.replace("rcases h_closeF_old with ⟨ks, _, h_cvO, closeF, h_mt⟩ | _",
                                  "rcases h_closeF_old with ⟨ks, h_ltF, h_cvO, closeF, h_mt⟩ | _", 1)
        new = """exact (Classical.em (s_prep.indents = sc.indents)).elim (fun h_eq => by
                    by_cases ht : (s_prep.col : Int) = s_prep.currentIndent ∧
                        atSequenceIndent s_prep = false
                    · obtain ⟨e, he, hm⟩ := mapTop_of_atSequenceIndent_false
                        (IndentStackBase.preprocess_base h_preprocess h_base) ht.1 ht.2
                      have hecol : e.column = (k : Int) := by
                        have h := ht.1
                        unfold ScannerState.currentIndent at h
                        rw [he] at h
                        simp only at h
                        omega
                      have hem : e ∈ sc.indents := by
                        rw [← h_eq]
                        exact Array.mem_of_getElem? (by rw [← Array.back?_eq_getElem?]; exact he)
                      by_cases hcover : ∃ lo : Nat, lo ≤ k ∧ IndentStackCover.Covered lo ks sc
                      · obtain ⟨lo, hlo, hc⟩ := hcover
                        have hnn : (lo : Int) ≤ e.column := by rw [hecol]; exact Int.ofNat_le.mpr hlo
                        have hframe := hc e hem hm hnn
                        rw [hecol, Int.toNat_natCast] at hframe
                        exact (hmem hframe).elim
                      · by_cases hk : n = k
                        · rcases h_mt with route | noRoute
                          · refine Or.inl ⟨ks, ?_, ?_⟩
                            · intro fr hf
                              have hb := h_ltF fr hf
                              omega
                            · intro sp_fin h_tail
                              have h_tail_n : SCompactMapTail n sp_mid sp_fin := by
                                rw [hk]
                                exact h_tail
                              exact route (mapTop_of_indents_eq h_eq.symm ⟨e, he, hm⟩)
                                sp_mid h_ssl sp_mid (SCompactSeqTail.nil n sp_mid) sp_fin h_tail_n
                          · exact Or.inr noRoute
                        · exact Or.inr trivial
                    · exact Or.inr trivial)"""
    else:
        raise ValueError(mode)
    p.write_text(s[:start] + section.replace(old, new, 1) + s[stop:])
else:
    # Identical h_res_land premise flip to owner item 494; do not change guards.
    import json
    spec = json.loads(pathlib.Path("scripts/flips/item494_res_land_price.json").read_text())
    for patch in spec["files"][0]["patches"]:
        old, new = "\n".join(patch["old"]), "\n".join(patch["new"])
        assert s.count(old) == patch["count"]
        s = s.replace(old, new)
    p.write_text(s)
