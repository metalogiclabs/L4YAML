/- Before-proof target: replace the whole-input no-CR/LF check with a check of
the actual opening-to-closing span, using UTF-8 byte offsets correctly. Predict
that leading comments/blank lines and multiline values become admissible, while
a multiline key and top-level property-before-open remain excluded. No scanner
or grammar implementation is changed by this isolated experiment. -/
module
public import Research.FlowBlock.Producer
public meta import Research.FlowBlock.Producer
public meta import Research.FlowBlock.ProofPacket
public meta import L4YAML.Scanner.Scanner
public section
namespace FlowBlockResearch.LocalKeySpan
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.Serialization.SerializationWellFormed L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge L4YAML.Proofs.Serialization.TokenEvents
open OwnerWitness.P158 OwnerWitness.P159.W

/-- Only character-boundary offsets are used by the proved correspondence. -/
@[expose] def byteDrop : List Char → Nat → List Char
  | [],_ => []
  | c::rest,n => if n = 0 then c::rest else byteDrop rest (n-c.utf8Size)
lemma byteDrop_zero (cs : List Char) : byteDrop cs 0 = cs := by cases cs <;> simp [byteDrop]
lemma byteDrop_append (before rest : List Char) :
    byteDrop (before ++ rest) (listByteSize before) = rest := by
  induction before with
  | nil => simpa [listByteSize] using byteDrop_zero rest
  | cons c before ih =>
    have hp := Char.utf8Size_pos c
    have hn : c.utf8Size + listByteSize before ≠ 0 := by omega
    simp only [List.cons_append,listByteSize,byteDrop,ite_eq_right hn]
    simpa using ih

@[expose] def remaining (s : ScannerState) := byteDrop s.input.toList s.offset
lemma remaining_corr {s : ScannerState} {p : SurfPos} (h : ScannerSurfCorr s p) : remaining s = p.chars := by
  obtain ⟨before,hin,hoff⟩ := h.input_prefix
  unfold remaining
  rw [hin,←hoff]
  exact byteDrop_append before p.chars

@[expose] def spanB (a b : List Char) : Bool :=
  (a.take (a.length-b.length)).all fun c => c != '\n' && c != '\r'
lemma spanB_noBreak {a b : SurfPos} (h : spanB a.chars b.chars = true) : ¬ BreakBetween a b := by
  rintro ⟨span,hspan,c,hmem,hbreak⟩
  have he : span = a.chars.take (a.chars.length-b.chars.length) := by
    change a.chars = span ++ b.chars at hspan
    rw [hspan,List.length_append,Nat.add_sub_cancel_right]
    simp
  have hc := (List.all_eq_true.mp h) c (he ▸ hmem)
  simp only [Bool.and_eq_true,bne_iff_ne] at hc
  have hb : c = '\n' ∨ c = '\r' := by
    simpa [L4YAML.CharPredicates.isLineBreakProp,L4YAML.CharPredicates.isLineFeedProp,
      L4YAML.CharPredicates.isCarriageReturnProp] using hbreak
  exact hb.elim hc.1 hc.2

@[expose] def localKeyWalkB (input : String) (k : Nat) : Bool :=
  walkB input k &&
    match scanNextToken_preprocess (scanSeed input),stateAt input (k+2) with
    | .ok (some (prep,_)),some sc => decide (sc.peek? = some ':') && spanB (remaining prep) (remaining sc)
    | _,_ => false

/-- Actual key production with a local byte-correct span check. Newlines outside
the flow key are unrestricted; no grammatical key or no-break premise is supplied. -/
lemma key_of_localWalk {input : String} {k : Nat} (h : localKeyWalkB input k = true) :
    ∃ base finish events sc, stateAt input (k+2) = some sc ∧
      ScannerSurfCorr sc finish ∧ TImplicitKey base finish events ∧
      goOut sc.tokens.toList [] = (events,[]) ∧
      ∃ prep c, scanNextToken_preprocess (scanSeed input) = .ok (some (prep,c)) ∧ ScannerSurfCorr prep base := by
  simp only [localKeyWalkB,Bool.and_eq_true] at h
  obtain ⟨hw,read⟩ := h
  obtain ⟨base,ev_pre,sc,hs,_,_,_,closed,hempty,prep,c,hpre,hbase⟩ := Producer.close_origin_of_walk_named hw
  subst ev_pre
  obtain ⟨finish,events,n,corr,content,hgo,_⟩ := closed
  rw [hpre,hs] at read
  simp only [Bool.and_eq_true,decide_eq_true_eq] at read
  obtain ⟨peek,span⟩ := read
  rw [remaining_corr hbase,remaining_corr corr] at span
  have more : sc.offset < sc.inputEnd := by
    by_cases hm : sc.offset < sc.inputEnd
    · exact hm
    · have : sc.peek? = none := by simp [ScannerState.peek?,hm]
      rw [this] at peek; cases peek
  have live : ¬ atEnd finish := by
    intro he
    obtain ⟨c,rest,hchars,_⟩ := peek_corr sc finish corr more
    rw [he] at hchars; cases hchars
  exact ⟨base,finish,events,sc,hs,corr,
    TraceKeyLift.implicitKey_of_flow (.content _ _ _ _ _ content) (spanB_noBreak span) live (.none _),
    by simpa using hgo,prep,c,hpre,hbase⟩

@[expose] def rows : List (String × Nat) :=
  [("# leading\n[a]: b",1),("\n\n[a]: b\n",1),("[a]:\n b",1),
   ("# α\n[é]: |\n  value\n",1),("[[a], {b: c}]:\n d",9),("[&x a, *x]: b\n",4)]
lemma rows_checked : (rows.all fun row => localKeyWalkB row.1 row.2) = true := by native_decide
lemma rows_produce (row : String × Nat) (hmem : row ∈ rows) :
    ∃ base finish events sc, stateAt row.1 (row.2+2) = some sc ∧
      ScannerSurfCorr sc finish ∧ TImplicitKey base finish events ∧
      goOut sc.tokens.toList [] = (events,[]) := by
  obtain ⟨base,finish,events,sc,hs,hcorr,hkey,hgo,_⟩ :=
    key_of_localWalk ((List.all_eq_true.mp rows_checked) row hmem)
  exact ⟨base,finish,events,sc,hs,hcorr,hkey,hgo⟩
lemma multiline_walk_present : walkB "[a,\n b]: c" 3 = true := by native_decide
lemma exclusions : ([("[a,\n b]: c",3),("&x [a]: b",1),("!t [a]: b",1)].all
    fun row => !(localKeyWalkB row.1 row.2)) = true := by native_decide
#print axioms remaining_corr
#print axioms key_of_localWalk
end FlowBlockResearch.LocalKeySpan
