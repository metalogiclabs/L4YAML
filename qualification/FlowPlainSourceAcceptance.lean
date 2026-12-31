import FlowCommentTypedStop
import GrammarNormalizedFold
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.Acceptance
open L4YAML.Proofs.ScalarCoupling
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.SurfaceSpan
open L4YAML.Tests.Guards.FlowCommentTypedStop
namespace L4YAML.Tests.Guards.FlowPlainSourceAcceptance

/-- All accepted continuation-line derivations share one terminal rule from
the original grammar, rather than a narrowed successful-fold endpoint. -/
theorem source_next_lines {n : Nat} {sp sp' : SurfPos}
    (hnext : GStar (PlainNextLineOk true n) sp sp') (hstop : FStop n .flowIn sp')
    (hend : n≤sp'.col) :
    ∀ (sc : ScannerState) (content : String) (ci fuel ie : Nat),
      ScannerSurfCorr sc sp → sc.inputEnd=ie → (n : Int)>sc.currentIndent →
      sp.col>0 → sp.chars.length<fuel →
      ∃ result p, collectPlainScalarLoop sc content "" fuel true ci ie=.ok result ∧
        ScannerSurfCorr result.state p ∧ GStar SSWhite sp' p ∧
        Keeps sc result.state ∧ content.length≤result.content.length := by
  induction hnext with
  | nil s =>
    intro sc content ci fuel ie hcorr hie hfloor hcol hfuel
    obtain ⟨res,p,hr,hcr,hw,hk,he⟩ := source_terminal hstop hend hcol sc hcorr hfloor fuel ci content hfuel
    rw [hie] at hr
    exact ⟨res,p,hr,hcr,hw,hk,by simp [he]⟩
  | cons s₁ s₂ s₃ hstep _ ih =>
    intro sc content ci fuel ie hcorr hie hfloor hcol hfuel
    obtain ⟨_, s_ws, t₁, t₂, t₃, t₄, hws, hb, hblank, hpre, hhash, hdoc, hch, hent⟩ := hstep
    obtain ⟨scw, spaces', kw, heqw, hcw, hkw, hlw, _⟩ :=
      collectPlainScalarLoop_whites hws sc content "" true ci ie hcorr hcol
    obtain ⟨hsp, htab, hnb⟩ := hch.landing_ok hhash
    have hl₁ := hb.length_lt
    have hl₂ := GStar_SLEmptyOk_length hblank
    have hl₃ := L4YAML.Proofs.Acceptance.flowLinePrefix_length hpre
    obtain ⟨hl₄, hcol₄⟩ := hch.len_col
    obtain ⟨folded,s',hc',hk',hstepF⟩ :=
      collectPlainScalarLoop_flowFold_step scw content spaces' ci (fuel-kw-1) ie hb hblank hpre hcw
        (by rw [hkw.currentIndent]; exact hfloor) hsp htab hnb hhash
    obtain ⟨c, heqc, hcc, hkc⟩ :=
      collectPlainScalarLoop_char_step s' _ "" ci ie hch hc'
        (fun _ => atDocumentBoundary_false_of_corr hc' hdoc) (fun _ => rfl)
    obtain ⟨sc₂, content₂, k₂, heq₂, hc₂, hk₂, hl₅, hcl₂, hlen₂⟩ :=
      collectPlainScalarLoop_entries hent s'.advance _ ci ie hcc (by omega)
    obtain ⟨result,p,hloop,hcr,hw,hkr,hlr⟩ :=
      ih hstop hend sc₂ content₂ ci (fuel-kw-2-k₂) ie hc₂
        (by rw [hk₂.2.1,hkc.2.1,hk'.2.1,hkw.2.1,hie])
        (by rw [((hkw.trans hk').trans (hkc.trans hk₂)).currentIndent]; exact hfloor)
        (by omega) (by omega)
    have hX : (content ++ folded ++ "" ++ String.singleton c).length =
        (content ++ folded).length + 1 := by simp [String.length_append]
    have hcf : content.length ≤ (content ++ folded).length := by simp [String.length_append]
    rw [hX] at hlen₂
    refine ⟨result,p,?_,hcr,hw,(((hkw.trans hk').trans hkc).trans hk₂).trans hkr,by omega⟩
    rw [show fuel=(fuel-kw-1+1)+kw by omega,heqw]
    apply hstepF result
    · rw [show fuel-kw-1=(fuel-kw-2-k₂+k₂)+1 by omega,heqc,heq₂]; exact hloop
    · omega

/-- Exact native plain-scalar acceptance with the original grammar terminal
condition. The source's endpoint and borrowed separator whitespace survive
in the result; the scanner need not be run successfully as a premise. -/
theorem scan_plain_source {n : Nat} {q m f : SurfPos} (sc : ScannerState)
    (hflow : sc.inFlow=true) (hcorr : ScannerSurfCorr sc q)
    (hfirst : SNsPlainOneLine .flowIn q m)
    (hnext : GStar (PlainNextLineOk true n) m f)
    (hstop : FStop n .flowIn f) (hend : n≤f.col)
    (hdoc : sc.col=0 → atDocumentBoundary sc=false)
    (hfloor : (n : Int)>sc.currentIndent) :
    ∃ t p content, scanPlainScalar sc=.ok t ∧ ScannerSurfCorr t p ∧
      GStar SSWhite f p ∧ t.tokens=sc.tokens.push {pos:=sc.currentPos,val:=.scalar content .plain} := by
  have hder := L4YAML.Tests.Guards.GrammarPlainAcceptance.flow_one_line_ok (Or.inl rfl) hfirst
  obtain ⟨s₁,hf,hstar⟩ : ∃ s₁, PlainFirstOk true q s₁ ∧ GStar (PlainEntryOk true) s₁ m :=
    match q,m,hder with
    | _,_,.mk _ s₁ _ hf hstar => ⟨s₁,hf,hstar⟩
  have hfuel := fuel_of_corr hcorr
  obtain ⟨hl₁,hcol₁⟩ := hf.len_col
  obtain ⟨c,heq₁,hc₁,hk₁⟩ := collectPlainScalarLoop_first_step sc
    (inFlow:=true) sc.col sc.inputEnd hf hcorr hdoc
  obtain ⟨sc₂,content₂,k₂,heq₂,hc₂,hk₂,hl₂,hcl₂,_⟩ :=
    collectPlainScalarLoop_entries hstar sc.advance (String.singleton c) sc.col sc.inputEnd hc₁ (by omega)
  obtain ⟨⟨rc,rs,rst,rt⟩,p,hloop₃,hcr,hw,hkr,_⟩ :=
    source_next_lines hnext hstop hend sc₂ content₂ sc.col
      ((sc.inputEnd-sc.offset+1)*2-(k₂+1)) sc.inputEnd hc₂
      (hk₁.trans hk₂).2.1 (by rw [(hk₁.trans hk₂).currentIndent]; exact hfloor)
      (by omega) (by omega)
  simp only at hcr hkr
  have hk := hk₁.trans (hk₂.trans hkr)
  have hloop : collectPlainScalarLoop sc "" "" ((sc.inputEnd-sc.offset+1)*2)
      true sc.col sc.inputEnd = .ok {content:=rc,spaces:=rs,state:=rst,terminated:=rt} := by
    rw [show (sc.inputEnd-sc.offset+1)*2 =
      (((sc.inputEnd-sc.offset+1)*2-(k₂+1))+k₂)+1 by omega,heq₁,heq₂]
    exact hloop₃
  refine ⟨{rst.emitAt sc.currentPos (.scalar (trimTrailingWS rc) .plain) with
      simpleKeyAllowed:=false,needIndentCheck:=false},p,trimTrailingWS rc,?_,
    corr_of_simpleKeyAllowed_needIndentCheck_update false false (corr_of_emitAt _ _ hcr),hw,?_⟩
  · unfold scanPlainScalar
    simp only [hflow,ite_true,hloop,bind,Except.bind]
  · simp [ScannerState.emitAt,hk.1]

/-- All original positive-floor flow-in plain scalars, including multiline
continuations, split CRLF and comment separators, are accepted by the
repaired native plain scanner at their source-owned landing. -/
theorem scan_plain_original_positive {n : Nat} {q f : SurfPos} (sc : ScannerState)
    (hflow : sc.inFlow=true) (hcorr : ScannerSurfCorr sc q)
    (hder : SNsPlain n .flowIn q f) (hstop : FStop n .flowIn f)
    (hn : 0<n) (hq : n≤q.col) (hfloor : (n : Int)>sc.currentIndent) :
    ∃ t p content, scanPlainScalar sc=.ok t ∧ ScannerSurfCorr t p ∧
      GStar SSWhite f p ∧ t.tokens=sc.tokens.push {pos:=sc.currentPos,val:=.scalar content .plain} := by
  have hend := L4YAML.Tests.Guards.GrammarFlowLayout.plain_ge hder hq
  have hdoc : sc.col=0 → atDocumentBoundary sc=false := by
    intro hz; have h := hcorr.col_eq; omega
  change SNsPlainMultiLine n .flowIn q f at hder
  cases hder with
  | mk _ _ hfirst hnext =>
    exact scan_plain_source sc hflow hcorr hfirst
      (GStar.imp' (fun _ _ h => L4YAML.Tests.Guards.GrammarNormalizedFold.flow_nextLine_ok_positive
        (Or.inl rfl) hn h) hnext) hstop hend hdoc hfloor

#print axioms scan_plain_original_positive
#print axioms scan_plain_source
#print axioms source_next_lines
end L4YAML.Tests.Guards.FlowPlainSourceAcceptance
