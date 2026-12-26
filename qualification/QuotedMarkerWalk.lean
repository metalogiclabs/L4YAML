import GrammarRenewalSingleQuote
import GrammarDocumentWindow
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.ScalarProduction (peek_some_sp peek_some_has_more foldQuotedNewlines_prod parseHexEscape_prod)
open L4YAML.Tests.Guards.DoubleQuotedWalk (fold_lt fold_ctors trailing_ctors chars_nil)
open L4YAML.Tests.Guards.FlowPlainExactMarker
namespace L4YAML.Tests.Guards.QuotedMarkerWalk

lemma dq_le (cs : List Char) (col : Nat) : (dqScan cs col).chars.length≤cs.length := by
  fun_induction dqScan cs col <;> simp_all <;> omega
lemma sq_le (cs : List Char) (col : Nat) : (sqScan cs col).chars.length≤cs.length := by
  fun_induction sqScan cs col <;> simp_all <;> omega
lemma dq_short (cs : List Char) (col : Nat) : cs≠[] → (dqScan cs col).chars.length<cs.length := by
  fun_induction dqScan cs col <;> simp_all
  · rename_i c cs col ih
    have hh := dq_le cs (if c='\n' ∨ c='\r' then 0 else col+2)
    omega
  · rename_i c cs col h1 h2 h3 ih
    have hh := dq_le cs (if c='\n' ∨ c='\r' then 0 else col+1)
    omega
lemma sq_short (cs : List Char) (col : Nat) : cs≠[] → (sqScan cs col).chars.length<cs.length := by
  fun_induction sqScan cs col <;> simp_all
  · rename_i cs col ih
    have hh := sq_le cs (col+2)
    omega
  · rename_i c cs col h1 ih
    have hh := sq_le cs (if c='\n' ∨ c='\r' then 0 else col+1)
    omega

lemma fold_free {a b c d z : SurfPos} (hfree : SForbiddenFree a z)
    (hb : SBBreak a b) (he : GStar (SLEmpty 0 .flowIn) b c)
    (hp : SFlowLinePrefix 0 c d) (hshort : d.chars≠[] → z.chars.length<d.chars.length) :
    ExactMarkerFree d ∧ SForbiddenFree d z := by
  have hbs := sbBreak_suffix hb
  have hes := gstar_suffix (fun _ _ h => sLEmpty_suffix h) he
  have hps := sFlowLinePrefix_suffix hp
  have hds := hps.trans (hes.trans hbs)
  have hgood := (sbBreak_ls hb) a.chars (List.suffix_refl _) (by intro _ hlt; omega)
  have hgood' := (gstar_ls sLEmpty_ls (fun _ _ h => sLEmpty_suffix h)) he a.chars hbs hgood
  have hline := sFlowLinePrefix_ls hp a.chars (hes.trans hbs) hgood'
  have hmark : ExactMarkerFree d := by
    by_cases hem : d.chars=[]
    · intro _ h; rw [hem] at h; cases h
    · exact marker_free_inside hfree hds hline (fold_lt hb he hp) (hshort hem)
  obtain ⟨pre,hpre⟩ := hds
  exact ⟨hmark,hfree.restrict hpre.symm hmark⟩

lemma dq_fold {a b c d z : SurfPos} (hfree : SForbiddenFree a z)
    (hscan : dqScanP a=z) (hb : SBBreak a b) (he : GStar (SLEmpty 0 .flowIn) b c)
    (hp : SFlowLinePrefix 0 c d) : dqScanP d=z ∧ ExactMarkerFree d ∧ SForbiddenFree d z := by
  have hd : dqScanP d=z := ((dqScanP_ws.sbbreak hb).trans ((dqScanP_ws.gstar_slEmpty he).trans
    (dqScanP_ws.flowLinePrefix hp))).symm.trans hscan
  exact ⟨hd,fold_free hfree hb he hp (fun hn => by rw [←hd]; exact dq_short _ _ hn)⟩

lemma sq_fold {a b c d z : SurfPos} (hfree : SForbiddenFree a z)
    (hscan : sqScanP a=z) (hb : SBBreak a b) (he : GStar (SLEmpty 0 .flowIn) b c)
    (hp : SFlowLinePrefix 0 c d) : sqScanP d=z ∧ ExactMarkerFree d ∧ SForbiddenFree d z := by
  have hd : sqScanP d=z := ((sqScanP_ws.sbbreak hb).trans ((sqScanP_ws.gstar_slEmpty he).trans
    (sqScanP_ws.flowLinePrefix hp))).symm.trans hscan
  exact ⟨hd,fold_free hfree hb he hp (fun hn => by rw [←hd]; exact sq_short _ _ hn)⟩

lemma escape_land_col {s s' : ScannerState} {c ch : Char} {rest : List Char} {col : Nat}
    (hc : ScannerSurfCorr s ⟨c :: rest, col⟩) (hpk : s.peek? = some c) (h : processEscape s = .ok (ch, s')) :
    ∃ ds rest', rest = ds ++ rest' ∧ (∀ d ∈ ds, isNsHexDigit d) ∧
        ScannerSurfCorr s' ⟨rest',col+1+ds.length⟩ := by
  obtain rfl : col = s.col := hc.col_eq
  have hex : ∀ {n : Nat}, c ≠ '\n' → c ≠ '\r' → parseHexEscape s.advance n = .ok (ch, s') →
      ∃ ds rest', rest = ds ++ rest' ∧ (∀ d ∈ ds, isNsHexDigit d) ∧ ScannerSurfCorr s' ⟨rest',s.col+1+ds.length⟩ := by
    intro n h1 h2 h
    obtain ⟨ds,r,hch,hl,hhex,hc',_⟩ := parseHexEscape_prod s.advance rest _ n
      (advance_non_newline_corr s _ rest hc (peek_some_has_more hpk) h1 h2) h
    exact ⟨ds,r,hch,hhex,by rw [hl]; exact hc'⟩
  unfold processEscape at h
  split at h
  · simp at h
  · rename_i c' hpk'
    obtain rfl : c'=c := Option.some.inj (hpk'.symm.trans hpk)
    dsimp only [] at h
    split at h <;> first
      | exact hex (by decide) (by decide) h
      | (obtain ⟨_,rfl⟩ := h
         exact ⟨[],rest,rfl,by simp,by simpa using advance_non_newline_corr s _ rest hc (peek_some_has_more hpk) (by decide) (by decide)⟩)
      | simp at h

lemma dq_hex_run {rest : List Char} : ∀ ds : List Char, (∀ d ∈ ds, isNsHexDigit d) → ∀ col,
    dqScan (ds++rest) col=dqScan rest (col+ds.length)
  | [],_,_ => by simp
  | d::ds,h,col => by
    rw [List.cons_append,dqScan_hex (h d (by simp)),dq_hex_run ds (fun x hx => h x (by simp [hx]))]
    congr 1; simp; omega

lemma sq_loop (fuel : Nat) : ∀ (sc : ScannerState) (sp z : SurfPos) (content : String)
    (startPos : YamlPos) (inFlow : Bool) (ci : Int) (ie : Nat) (e : ScanError),
    ScannerSurfCorr sc sp → sqScanP sp=z → SForbiddenFree sp z →
    collectSingleQuotedLoop sc content fuel startPos inFlow ci ie=.error e → e.ctorIdx=14 → False := by
  induction fuel with
  | zero => intro sc sp z content startPos inFlow ci ie e hc he hf h hk; simp [collectSingleQuotedLoop] at h; subst e; exact (Nat.ne_of_beq_eq_false rfl) hk
  | succ fuel ih =>
    intro sc sp z content startPos inFlow ci ie e hcorr hend hfree h hk
    unfold collectSingleQuotedLoop at h
    split at h
    · cases h; exact (Nat.ne_of_beq_eq_false rfl) hk
    · rename_i hpeek
      obtain ⟨rest,rfl⟩ := peek_some_sp hcorr hpeek
      have hc1 := advance_non_newline_corr sc _ rest hcorr (peek_some_has_more hpeek) (by decide) (by decide)
      dsimp only [] at h
      split at h
      · rename_i hpeek2
        obtain ⟨rest2,hrest⟩ := peek_some_sp hc1 hpeek2
        obtain rfl : rest='\''::rest2 := congrArg SurfPos.chars hrest
        have hc2 := L4YAML.Proofs.Acceptance.advance_corr hc1 (by decide) (by decide)
        apply ih _ _ z _ _ _ _ _ e hc2 ?_ ?_ h hk
        · exact hend
        · exact hfree.restrict (p:=['\'','\'']) rfl (by simp)
      · cases h
    · rename_i c hne_quote hpeek
      obtain ⟨rest,rfl⟩ := peek_some_sp hcorr hpeek
      have hq : c≠'\'' := by rintro rfl; exact hne_quote rfl
      split at h
      · rename_i hlb
        simp only [bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at h
        split at h
        · rename_i hfold; cases h; exact absurd (fold_ctors hfold) (by omega)
        · rename_i fold_result hfold
          obtain ⟨folded,s_fold⟩ := fold_result
          obtain ⟨_,_,sp3,hbr,hem,hpre,hc3⟩ := foldQuotedNewlines_prod sc _ c hcorr hpeek hlb hfold
          obtain ⟨hd,hm,hf⟩ := sq_fold hfree hend hbr hem hpre
          have hmark := boundary_false hc3 hm
          split at h
          · simp [atDocumentBoundary] at hmark; simp_all
          · split at h
            · cases h; exact (Nat.ne_of_beq_eq_false rfl) hk
            · exact ih _ _ _ _ _ _ _ _ _ hc3 hd hf h hk
      · rename_i hlb
        split at h
        · cases h; exact (Nat.ne_of_beq_eq_false rfl) hk
        · have hn1 : c≠'\n' := by rintro rfl; exact hlb (by decide)
          have hn2 : c≠'\r' := by rintro rfl; exact hlb (by decide)
          have hc1 := advance_non_newline_corr sc c rest hcorr (peek_some_has_more hpeek) hn1 hn2
          apply ih _ _ z _ _ _ _ _ e hc1 ?_ ?_ h hk
          · cases rest <;> simpa [sqScanP,sqScan,hq,hn1,hn2] using hend
          · exact hfree.restrict (p:=[c]) rfl (by simp)

lemma dq_loop (fuel : Nat) : ∀ (sc : ScannerState) (sp z : SurfPos) (content : String)
    (startPos : YamlPos) (inFlow : Bool) (ci : Int) (ie pl : Nat) (e : ScanError),
    ScannerSurfCorr sc sp → dqScanP sp=z → SForbiddenFree sp z →
    collectDoubleQuotedLoop sc content fuel startPos inFlow ci ie pl=.error e → e.ctorIdx=14 → False := by
  induction fuel with
  | zero => intro sc sp z content startPos inFlow ci ie pl e hc he hf h hk; simp [collectDoubleQuotedLoop] at h; subst e; exact (Nat.ne_of_beq_eq_false rfl) hk
  | succ fuel ih =>
    intro sc sp z content startPos inFlow ci ie pl e hcorr hend hfree h hk
    unfold collectDoubleQuotedLoop at h
    split at h
    · cases h; exact (Nat.ne_of_beq_eq_false rfl) hk
    · cases h
    · rename_i hpeek
      obtain ⟨rest,rfl⟩ := peek_some_sp hcorr hpeek
      have hc1 := advance_non_newline_corr sc _ rest hcorr (peek_some_has_more hpeek) (by decide) (by decide)
      have hf1 : SForbiddenFree ⟨rest,sc.col+1⟩ z := hfree.restrict (p:=['\\']) rfl (by simp)
      dsimp only [] at h
      split at h
      · rename_i c2 hpeek2
        obtain ⟨rest2,hr2⟩ := peek_some_sp hc1 hpeek2
        obtain rfl : rest=c2::rest2 := congrArg SurfPos.chars hr2
        split at h
        · rename_i hlb
          simp only [bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at h
          split at h
          · rename_i hfold; cases h; exact absurd (fold_ctors hfold) (by omega)
          · rename_i fold_result hfold
            obtain ⟨folded,s_fold⟩ := fold_result
            obtain ⟨_,_,sp3,hbr,hem,hpre,hc3⟩ := foldQuotedNewlines_prod sc.advance _ c2 hc1 hpeek2 hlb hfold
            have he1 : dqScanP ⟨c2::rest2,sc.col+1⟩=z := by
              rcases L4YAML.Tests.Guards.QuotedSites.break_cases hlb with rfl|rfl <;> simpa [dqScanP,dqScan] using hend
            obtain ⟨hd,hm,hf⟩ := dq_fold hf1 he1 hbr hem hpre
            have hmark := boundary_false hc3 hm
            split at h
            · simp [atDocumentBoundary] at hmark; simp_all
            · split at h
              · cases h; exact (Nat.ne_of_beq_eq_false rfl) hk
              · exact ih _ _ _ _ _ _ _ _ _ _ hc3 hd hf h hk
        · rename_i hlb
          simp only [bind,Except.bind] at h
          split at h
          · rename_i hproc; cases h
            have hno : e.ctorIdx≠14 := by
              unfold processEscape at hproc
              split at hproc
              · cases hproc; exact Nat.ne_of_beq_eq_false rfl
              · dsimp only [] at hproc
                split at hproc <;> try (first | (cases hproc; done) | (cases hproc; exact Nat.ne_of_beq_eq_false rfl))
                all_goals unfold parseHexEscape at hproc; dsimp only [] at hproc; split at hproc <;>
                  first | (cases hproc; exact Nat.ne_of_beq_eq_false rfl) | (split at hproc <;> cases hproc <;> exact Nat.ne_of_beq_eq_false rfl)
            exact hno hk
          · rename_i er hproc
            obtain ⟨ch,s2⟩ := er
            obtain ⟨ds,rest',rfl,hds,hc2⟩ := escape_land_col hc1 hpeek2 hproc
            have hn1 : c2≠'\n' := by rintro rfl; exact hlb (by decide)
            have hn2 : c2≠'\r' := by rintro rfl; exact hlb (by decide)
            have he2 : dqScanP ⟨rest',sc.col+1+1+ds.length⟩=z := by
              simp only [dqScanP,dqScan,hn1,hn2,false_or,ite_false] at hend
              rw [dq_hex_run ds hds] at hend
              exact hend
            have hf2 : SForbiddenFree ⟨rest',sc.col+1+1+ds.length⟩ z :=
              hfree.restrict (p:='\\'::c2::ds) rfl (by simp)
            exact ih _ _ _ _ _ _ _ _ _ _ hc2 he2 hf2 h hk
      · cases h; exact (Nat.ne_of_beq_eq_false rfl) hk
    · rename_i c hne_dq hne_bs hpeek
      obtain ⟨rest,rfl⟩ := peek_some_sp hcorr hpeek
      have hq : c≠'"' := by rintro rfl; exact hne_dq rfl
      have hb : c≠'\\' := by rintro rfl; exact hne_bs rfl
      split at h
      · rename_i hlb
        simp only [bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at h
        split at h
        · rename_i hfold; cases h; exact absurd (fold_ctors hfold) (by omega)
        · rename_i fold_result hfold
          obtain ⟨folded,s_fold⟩ := fold_result
          obtain ⟨_,_,sp3,hbr,hem,hpre,hc3⟩ := foldQuotedNewlines_prod sc _ c hcorr hpeek hlb hfold
          obtain ⟨hd,hm,hf⟩ := dq_fold hfree hend hbr hem hpre
          have hmark := boundary_false hc3 hm
          split at h
          · simp [atDocumentBoundary] at hmark; simp_all
          · split at h
            · cases h; exact (Nat.ne_of_beq_eq_false rfl) hk
            · exact ih _ _ _ _ _ _ _ _ _ _ hc3 hd hf h hk
      · rename_i hlb
        split at h
        · cases h; exact (Nat.ne_of_beq_eq_false rfl) hk
        · have hn1 : c≠'\n' := by rintro rfl; exact hlb (by decide)
          have hn2 : c≠'\r' := by rintro rfl; exact hlb (by decide)
          have hc1 := advance_non_newline_corr sc c rest hcorr (peek_some_has_more hpeek) hn1 hn2
          apply ih _ _ z _ _ _ _ _ _ e hc1 ?_ ?_ h hk
          · cases rest <;> simpa [dqScanP,dqScan,hq,hb,hn1,hn2] using hend
          · exact hfree.restrict (p:=[c]) rfl (by simp)
lemma dq_dispatch {p : ScannerState} {q z : SurfPos} {e : ScanError} {n : Nat} {ctx : YamlContext}
    (hq : ScannerSurfCorr p q) (hpk : p.peek?=some '"') (hg : SCDoubleQuoted n ctx q z)
    (hfree : SForbiddenFree q z) (h : scanNextToken_dispatchContent p '"'=.error e) :
    e.ctorIdx≠14 := by
  intro hk
  obtain ⟨rest,rfl⟩ := peek_some_sp hq hpk
  have hc1 := advance_non_newline_corr p _ rest hq (peek_some_has_more hpk) (by decide) (by decide)
  have hend := (dq_end hg).symm
  have hf : SForbiddenFree ⟨rest,p.col+1⟩ z := hfree.restrict (p:=['"']) rfl (by simp)
  cases hs : scanDoubleQuoted p with
  | ok s' => simp [scanNextToken_dispatchContent, hs, bind, Except.bind, pure, Except.pure] at h
  | error e' =>
    obtain rfl : e'=e := by simpa [scanNextToken_dispatchContent,hs,bind,Except.bind,pure,Except.pure] using h
    unfold scanDoubleQuoted at hs
    simp only [bind,Except.bind] at hs
    split at hs
    · rename_i hloop; cases hs
      exact dq_loop _ _ _ _ _ _ _ _ _ _ _ hc1 hend hf hloop hk
    · repeat' split at hs
      all_goals first | (cases hs; done) | (rename_i ht; cases hs; exact absurd (trailing_ctors ht) (by omega))

lemma sq_dispatch {p : ScannerState} {q z : SurfPos} {e : ScanError} {n : Nat} {ctx : YamlContext}
    (hq : ScannerSurfCorr p q) (hpk : p.peek?=some '\'') (hg : SCSingleQuoted n ctx q z) (hn : NotQuote z)
    (hfree : SForbiddenFree q z) (h : scanNextToken_dispatchContent p '\''=.error e) :
    e.ctorIdx≠14 := by
  intro hk
  obtain ⟨rest,rfl⟩ := peek_some_sp hq hpk
  have hc1 := advance_non_newline_corr p _ rest hq (peek_some_has_more hpk) (by decide) (by decide)
  have hend := (sq_end hg hn).symm
  have hf : SForbiddenFree ⟨rest,p.col+1⟩ z := hfree.restrict (p:=['\'']) rfl (by simp)
  cases hs : scanSingleQuoted p with
  | ok s' => simp [scanNextToken_dispatchContent, hs, bind, Except.bind, pure, Except.pure] at h
  | error e' =>
    obtain rfl : e'=e := by simpa [scanNextToken_dispatchContent,hs,bind,Except.bind,pure,Except.pure] using h
    unfold scanSingleQuoted at hs
    simp only [bind,Except.bind] at hs
    split at hs
    · rename_i hloop; cases hs
      exact sq_loop _ _ _ _ _ _ _ _ _ _ hc1 hend hf hloop hk
    · repeat' split at hs
      all_goals first | (cases hs; done) | (rename_i ht; cases hs; exact absurd (trailing_ctors ht) (by omega))

#print axioms dq_loop
#print axioms sq_loop
end L4YAML.Tests.Guards.QuotedMarkerWalk

