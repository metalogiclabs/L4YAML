"""Bounded real-carrier migration after the qualified full-route interface.
Only the no-content explicit-question -> own explicit-colon lane is migrated.
All old singleton consumers are retained as controls. No changed runtime or
grammar and no strict-retirement prediction. Exact anchors checked in advance.
"""
import pathlib, subprocess
p=pathlib.Path("L4YAML/Proofs/Production/StreamAccum.lean")
assert subprocess.check_output(["git","rev-parse","HEAD"],text=True).strip()=="d1ed51182c266e4ad0345b147dc2ba571a1ed996"
s=p.read_text()
patches=[
  [
    "/-- **The enclosing sequence's own remaining tail**",
    "/-- A uniform, still-open explicit-entry continuation. The lower widths and\n    their optional scanner cover are fixed before any future entry syntax is\n    supplied. This carrier is separate from the open-key KeyFrames bottom. -/\ndef RichQuestionRoute (sp_start : SurfPos) (n : Nat) (sp_q : SurfPos)\n    (sc : ScannerState) : Prop :=\n  ∃ ks : List FrameLevel, (∀ fr ∈ ks, fr.width ≤ n) ∧\n    ((∃ lo : Nat, IndentStackCover.Floor lo n (FrameLevel.map n :: ks) ∧\n      IndentStackCover.Covered lo (FrameLevel.map n :: ks) sc) ∨ True) ∧\n    ∀ sp_v, SBlockMapEntry n sp_q sp_v →\n      ResumeFrames (SLYamlStream sp_start) (FrameLevel.map n :: ks) sp_v\n\n/-- The uniform own-entry route after substituting an empty key at its landing.\n    The witness list is outside the future comments, colon and value binders. -/\ndef RichEmptyValueRoute (sp_start sp_gram : SurfPos) (sc : ScannerState) : Prop :=\n  ∃ nv : Nat, ∃ ks : List FrameLevel, (∀ fr ∈ ks, fr.width ≤ nv) ∧\n    ((∃ lo : Nat, IndentStackCover.Floor lo nv (FrameLevel.map nv :: ks) ∧\n      IndentStackCover.Covered lo (FrameLevel.map nv :: ks) sc) ∨ True) ∧\n    ∀ sp_m sp_i sp_c : SurfPos,\n      SSLComments sp_gram sp_m → SIndent nv sp_m sp_i → GLit ':' sp_i sp_c →\n      ∀ sp_v : SurfPos, SBlockIndented nv .blockOut sp_c sp_v →\n      ResumeFrames (SLYamlStream sp_start) (FrameLevel.map nv :: ks) sp_v\n\n/-- **The enclosing sequence's own remaining tail**",
    1
  ],
  [
    "        (∀ sp_v : SurfPos, SBlockMapEntry n sp_q sp_v →\n        ∀ sp_e : SurfPos, SCompactMapTail n sp_v sp_e →\n          SLYamlStream sp_start sp_e) ∧\n        ((∀ nv ∈ RegisterWitness.markedCols sc,",
    "        ((∀ sp_v : SurfPos, SBlockMapEntry n sp_q sp_v →\n        ∀ sp_e : SurfPos, SCompactMapTail n sp_v sp_e →\n          SLYamlStream sp_start sp_e) ∧\n         (RichQuestionRoute sp_start n sp_q sc ∨ True)) ∧\n        ((∀ nv ∈ RegisterWitness.markedCols sc,",
    1
  ],
  [
    "      (∀ sp_v : SurfPos, SBlockMapEntry n sp_q sp_v →\n      ∀ sp_e : SurfPos, SCompactMapTail n sp_v sp_e →\n        SLYamlStream sp_start sp_e) ∧\n      ((∀ nv ∈ RegisterWitness.markedCols sc,",
    "      ((∀ sp_v : SurfPos, SBlockMapEntry n sp_q sp_v →\n      ∀ sp_e : SurfPos, SCompactMapTail n sp_v sp_e →\n        SLYamlStream sp_start sp_e) ∧\n       (RichQuestionRoute sp_start n sp_q sc ∨ True)) ∧\n      ((∀ nv ∈ RegisterWitness.markedCols sc,",
    1
  ],
  [
    "      (∀ sp_v : SurfPos, SBlockMapEntry (n + 1 + m) sp_q sp_v →\n      ∀ sp_e : SurfPos, SCompactMapTail (n + 1 + m) sp_v sp_e →\n        SLYamlStream sp_start sp_e) ∧\n      ((∀ nv ∈ RegisterWitness.markedCols s',",
    "      ((∀ sp_v : SurfPos, SBlockMapEntry (n + 1 + m) sp_q sp_v →\n      ∀ sp_e : SurfPos, SCompactMapTail (n + 1 + m) sp_v sp_e →\n        SLYamlStream sp_start sp_e) ∧\n       (RichQuestionRoute sp_start (n + 1 + m) sp_q s' ∨ True)) ∧\n      ((∀ nv ∈ RegisterWitness.markedCols s',",
    1
  ],
  [
    "(Or.inl ⟨sp_ind, h_lit, h_route51F,",
    "(Or.inl ⟨sp_ind, h_lit, ⟨h_route51F, Or.inl ⟨ksF, h_ltF, h_covF, h_routeOwnF⟩⟩,",
    1
  ],
  [
    "| Or.inr h => Or.inl ⟨sp_ind, h_qlit h, fun sp_v h_entry sp_e h_tail =>\n        h_close_old sp_e (SBlockIndented.compactMap n ctx m sp_entry sp_ind sp_e h_ind\n          (SCompactMap.mk (n + 1 + m) sp_ind sp_v sp_e h_entry h_tail)),",
    "| Or.inr h => Or.inl ⟨sp_ind, h_qlit h, ⟨(fun sp_v h_entry sp_e h_tail =>\n        h_close_old sp_e (SBlockIndented.compactMap n ctx m sp_entry sp_ind sp_e h_ind\n          (SCompactMap.mk (n + 1 + m) sp_ind sp_v sp_e h_entry h_tail))), Or.inr trivial⟩,",
    1
  ],
  [
    "explEntryChain_of_keyContent h_qlit route up",
    "explEntryChain_of_keyContent h_qlit route.1 up",
    4
  ],
  [
    "ResumeFrames.one (route sp_v (SBlockMapEntry.explicit",
    "ResumeFrames.one (route.1 sp_v (SBlockMapEntry.explicit",
    7
  ],
  [
    "ResumeFrames (SLYamlStream sp_start) [FrameLevel.map nv] sp_v) ∨ PackAlt sc)\n    -- Item 58: the slot travels with the park's own simple-key coordinate.",
    "ResumeFrames (SLYamlStream sp_start) [FrameLevel.map nv] sp_v) ∨ PackAlt sc)\n    (h_rich : RichEmptyValueRoute sp_start sp_gram sc ∨ True)\n    -- Item 58: the slot travels with the park's own simple-key coordinate.",
    1
  ],
  [
    "        have h_explicit := fun (hvp : ∀ sp_m sp_i sp_c : SurfPos,\n            SSLComments sp_gram sp_m → SIndent k sp_m sp_i → GLit ':' sp_i sp_c →\n            ∀ sp_v : SurfPos, SBlockIndented k .blockOut sp_c sp_v →\n            ResumeFrames (SLYamlStream sp_start) [FrameLevel.map k] sp_v) =>\n          colon_open_map_explicit sp_start sp_gram sp_mid _ k s_prep s'\n            sp_scan' h_stream_new [] (by simp) (Or.inr trivial) hvp h_ssl hcol_mid h_ind hcorr_prep hcorr_result\n            -- Item 76: the explicit VALUE line measures on the same datum the\n            -- keyless opener does — `h_vpack` carries no flag, and the\n            -- landing supplies one for every park off a line start.\n            (indicator_floor_colon_at_col_of_save\n              (by have := SIndent_col h_ind; rw [hcol_mid] at this; omega)\n              hcorr_prep (noflow_disp_of_noflow h_noflow)\n              (landing_or_park_save h_noflow h_larm (h_park.imp_left And.left) h_preprocess)\n              h_preprocess h_dispatch)\n            (preprocess_some_peek h_preprocess) (noflow_disp_of_noflow h_noflow)\n            (nic_false_of_indicator_noflow h_preprocess (noflow_disp_of_noflow h_noflow))\n            h_dispatch\n            -- Item 209: and the explicit `:`'s own TOP, off the same landing\n            -- floor — this opener pushes nothing, so the bound passes through.\n            (indicator_top_kv_at_col (Or.inl rfl)\n              (by have := SIndent_col h_ind; rw [hcol_mid] at this; omega)\n              hcorr_prep\n              (landing_or_park_save h_noflow h_larm (h_park.imp_left And.left) h_preprocess)\n              (noflow_disp_of_noflow h_noflow)\n              (dash_landing_floor h_noflow h_larm h_nic0 h_base h_preprocess)\n              h_dispatch)\n            -- Item 366: K7 at the landed `:` — the marked domain is a projection of THIS lemma's state\n            -- `sc` (Rule 8: decided here, no carrier); pays when only the landing column is marked.\n            ((Classical.em (RegisterWitness.MarkedColsIn s_prep [k])).elim (fun hdom =>\n                Or.inl ⟨PendingKeySound.preprocess_sound h_preprocess h_sound h_mono, hdom,\n                  fun _ => landing_or_park_save h_noflow h_larm (h_park.imp_left And.left) h_preprocess⟩)\n              (fun hnot => Or.inr (RegisterWitness.exists_mem_ne_of_not_markedColsIn hnot)))\n",
    "        have h_explicitFull := fun (ksF : List FrameLevel)\n            (h_ltF : ∀ fr ∈ ksF, fr.width ≤ k)\n            (h_covF : (∃ lo : Nat, IndentStackCover.Floor lo k (FrameLevel.map k :: ksF) ∧\n              IndentStackCover.Covered lo (FrameLevel.map k :: ksF) s') ∨ True)\n            (hvp : ∀ sp_m sp_i sp_c : SurfPos,\n            SSLComments sp_gram sp_m → SIndent k sp_m sp_i → GLit ':' sp_i sp_c →\n            ∀ sp_v : SurfPos, SBlockIndented k .blockOut sp_c sp_v →\n            ResumeFrames (SLYamlStream sp_start) (FrameLevel.map k :: ksF) sp_v) =>\n          colon_open_map_explicit sp_start sp_gram sp_mid _ k s_prep s'\n            sp_scan' h_stream_new ksF h_ltF h_covF hvp h_ssl hcol_mid h_ind hcorr_prep hcorr_result\n            -- Item 76: the explicit VALUE line measures on the same datum the\n            -- keyless opener does — `h_vpack` carries no flag, and the\n            -- landing supplies one for every park off a line start.\n            (indicator_floor_colon_at_col_of_save\n              (by have := SIndent_col h_ind; rw [hcol_mid] at this; omega)\n              hcorr_prep (noflow_disp_of_noflow h_noflow)\n              (landing_or_park_save h_noflow h_larm (h_park.imp_left And.left) h_preprocess)\n              h_preprocess h_dispatch)\n            (preprocess_some_peek h_preprocess) (noflow_disp_of_noflow h_noflow)\n            (nic_false_of_indicator_noflow h_preprocess (noflow_disp_of_noflow h_noflow))\n            h_dispatch\n            -- Item 209: and the explicit `:`'s own TOP, off the same landing\n            -- floor — this opener pushes nothing, so the bound passes through.\n            (indicator_top_kv_at_col (Or.inl rfl)\n              (by have := SIndent_col h_ind; rw [hcol_mid] at this; omega)\n              hcorr_prep\n              (landing_or_park_save h_noflow h_larm (h_park.imp_left And.left) h_preprocess)\n              (noflow_disp_of_noflow h_noflow)\n              (dash_landing_floor h_noflow h_larm h_nic0 h_base h_preprocess)\n              h_dispatch)\n            -- Item 366: K7 at the landed `:` — the marked domain is a projection of THIS lemma's state\n            -- `sc` (Rule 8: decided here, no carrier); pays when only the landing column is marked.\n            ((Classical.em (RegisterWitness.MarkedColsIn s_prep [k])).elim (fun hdom =>\n                Or.inl ⟨PendingKeySound.preprocess_sound h_preprocess h_sound h_mono, hdom,\n                  fun _ => landing_or_park_save h_noflow h_larm (h_park.imp_left And.left) h_preprocess⟩)\n              (fun hnot => Or.inr (RegisterWitness.exists_mem_ne_of_not_markedColsIn hnot)))\n        -- Retain the original uniform stack when the actual explicit value\n        -- reader matches its width. No generalized evidence is postulated.\n        have h_explicit := fun (hvp : ∀ sp_m sp_i sp_c : SurfPos,\n            SSLComments sp_gram sp_m → SIndent k sp_m sp_i → GLit ':' sp_i sp_c →\n            ∀ sp_v : SurfPos, SBlockIndented k .blockOut sp_c sp_v →\n            ResumeFrames (SLYamlStream sp_start) [FrameLevel.map k] sp_v) =>\n          (show ∃ sp_gram' sp_block' sp_flow' sp_scan'',\n            SLYamlStream sp_start sp_gram' ∧ BlockStack sp_gram' sp_block' ∧\n            FlowStackB sp_start 0 0 none s' 0 #[] #[] .sep sp_block' sp_flow' ∧\n            PendingNode s' false sp_start sp_flow' sp_scan'' ∧\n            ScannerSurfCorr s' sp_scan'' from by\n            rcases h_rich with ⟨nv, ksF, hlt, hcv, full⟩ | _\n            · by_cases hn : nv = k\n              · subst nv\n                have cv : (∃ lo : Nat, IndentStackCover.Floor lo k (FrameLevel.map k :: ksF) ∧\n                    IndentStackCover.Covered lo (FrameLevel.map k :: ksF) s') ∨ True := by\n                  rcases hcv with ⟨lo, hf, hc⟩ | _\n                  · rcases IndentStackCover.dispatchBlockIndicators_cover h_dispatch\n                      ((IndentStackCover.preprocess_cover h_preprocess hc).of_indents_eq\n                        (by split <;> rfl)) with hc' | ⟨j, _, hc'⟩\n                    · exact Or.inl ⟨lo, hf, hc'⟩\n                    · by_cases hj : j = k\n                      · subst j\n                        exact Or.inl ⟨lo, hf, hc'.mono (by intro fr hm; simpa using hm)⟩\n                      · exact Or.inr trivial\n                  · exact Or.inr trivial\n                exact h_explicitFull ksF hlt cv full\n              · exact h_explicitFull [] (by simp) (Or.inr trivial) hvp\n            · exact h_explicitFull [] (by simp) (Or.inr trivial) hvp)\n",
    1
  ],
  [
    "accum_block_on_closeThenBlock (h_sound := h_sound) (h_mcstep_ne := h_mcstep_ne)",
    "accum_block_on_closeThenBlock (h_sound := h_sound) (h_mcstep_ne := h_mcstep_ne) (h_rich := Or.inr trivial)",
    11
  ],
  [
    "accum_block_on_closeThenBlock (h_sound := h_sound) (h_mcstep_ne := h_mcstep_ne) (h_rich := Or.inr trivial) sc sp_start sp_scan s_prep s' c sp_prep sp_scan'\n        h_close_pending\n        -- ═══ **Item 192: this park's OWN frame",
    "accum_block_on_closeThenBlock (h_sound := h_sound) (h_mcstep_ne := h_mcstep_ne) (h_rich :=\n          match h_expl51 with\n          | Or.inl ⟨sp_q, h_qlit, route, _⟩ =>\n            route.2.imp (fun ⟨ks, hlt, hcv, full⟩ =>\n              ⟨nmv, ks, hlt, hcv, fun sp_m sp_i sp_c h_ssl h_ind h_lit sp_v h_sbi =>\n                full sp_v (SBlockMapEntry.explicit nmv sp_q sp_scan sp_m sp_i sp_c sp_v\n                  h_qlit (SBlockIndented.empty nmv .blockOut sp_scan sp_m h_ssl)\n                  h_ind h_lit h_sbi)⟩) id\n          | Or.inr _ => Or.inr trivial) sc sp_start sp_scan s_prep s' c sp_prep sp_scan'\n        h_close_pending\n        -- ═══ **Item 192: this park's OWN frame",
    1
  ]
]
for old,new,count in patches:
    assert s.count(old)==count, (old[:160],s.count(old),count)
    s=s.replace(old,new)
p.write_text(s)
