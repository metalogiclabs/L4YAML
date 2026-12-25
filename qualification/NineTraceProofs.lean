import L4YAML
import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
import L4YAML.Proofs.Scanner.KeySlot
import L4YAML.Proofs.Scanner.PropsAdjacent
import L4YAML.Proofs.Serialization.TraceOf.UniqueStream
import Tests.TraceEnum
open L4YAML L4YAML.Scanner L4YAML.Emit L4YAML.TokenParser L4YAML.Surface
open L4YAML.Proofs L4YAML.Proofs.ParserGrammable L4YAML.Proofs.IndentStackCover
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.TraceOf.FlowWalk L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StructureProduction
open L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.Serialization.TraceOf.Converse
open L4YAML.Proofs.PreprocessIndentStable L4YAML.Proofs.ScannerCoupling
open L4YAML.Proofs.ScannerAllowDirectives L4YAML.CharPredicates
open Tests
namespace Tests.AdversarialInstantiation
set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace P107
def stepsOf (s : String) : Option (List (ScannerState × ScannerState)) := Id.run do
  let s0 := (ScannerState.mk' s).emit .streamStart
  let s0 := match s0.peek? with
    | some '\uFEFF' => s0.consumeBOM
    | _ => s0
  let mut sc := s0
  let mut acc : List (ScannerState × ScannerState) := []
  for _ in [0:(s.utf8ByteSize + 1) * 4] do
    match scanNextToken sc with
    | .error _ => return none
    | .ok none => return some acc.reverse
    | .ok (some s') => acc := (sc, s') :: acc; sc := s'
  return none
end P107

namespace P269
def nodeLastB (sc : ScannerState) : Bool :=
  match sc.tokens.back? with
  | some t => (match t.val with
    | .flowSequenceEnd | .flowMappingEnd => true
    | v => v.isNodeBody)
  | none => false
end P269

namespace P269
lemma nodeLast_of {sc : ScannerState} (h : nodeLastB sc = true) :
    L4YAML.Proofs.Serialization.TraceOf.StreamBridge.NodeLast sc := by
  unfold nodeLastB at h
  cases hb : sc.tokens.back? with
  | none => simp [hb] at h
  | some t =>
    refine ⟨t, hb, ?_⟩
    rw [hb] at h
    cases hv : t.val <;> simp_all
end P269

namespace P269
lemma not_nodeLast_of {sc : ScannerState} (h : nodeLastB sc = false) :
    ¬ L4YAML.Proofs.Serialization.TraceOf.StreamBridge.NodeLast sc := by
  rintro ⟨t, hb, ht⟩
  unfold nodeLastB at h
  rw [hb] at h
  cases hv : t.val <;> simp_all
end P269

namespace P269
def finLastB (sc : ScannerState) : Bool :=
  nodeLastB sc || ((match sc.tokens.back? with | some t => t.val.isNodeProperty | none => false) &&
    (L4YAML.Scanner.danglingNodePos? sc).isSome)
end P269

namespace P269
lemma not_finishedLast_of {sc : ScannerState} (h : finLastB sc = false) :
    ¬ L4YAML.Proofs.Serialization.TraceOf.StreamBridge.FinishedLast sc := by
  simp only [finLastB, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at h
  rintro (hn | ⟨⟨t, hb, ht⟩, hd, -⟩)
  · exact not_nodeLast_of h.1 hn
  · rcases h.2 with h2 | h2
    · rw [hb] at h2; simp [ht] at h2
    · cases hx : L4YAML.Scanner.danglingNodePos? sc with
      | none => exact hd hx
      | some _ => rw [hx] at h2; cases h2
end P269

namespace P269
def dashLeftB (sc : ScannerState) (n : Nat) : Bool :=
  match sc.tokens.back? with
  | some t => (match t.val with | .blockEntry => decide (t.pos.col < n) | _ => false)
  | none => false
end P269

namespace P269
lemma not_dashLeft_of {sc : ScannerState} {n : Nat} (h : dashLeftB sc n = false) :
    ¬ ∃ t, sc.tokens.back? = some t ∧ t.val = .blockEntry ∧ t.pos.col < n := by
  rintro ⟨t, ht, hv, hc⟩
  unfold dashLeftB at h
  rw [ht] at h
  simp [hv] at h
  omega
end P269

namespace P146
def ad (s : ScannerState) : ScannerState :=
  if s.allowDirectives then { s with allowDirectives := false, documentEverStarted := true } else s
end P146

namespace P165
def entryLastB (s : ScannerState) : Bool :=
  match s.tokens.back? with
  | some t => (match t.val with
    | .blockEntry | .key => true
    | .value => s.implicitValueLine != some s.line
    | _ => false)
  | none => false
end P165

namespace P165
lemma entryLast_iff_B {s : ScannerState} : EntryLast s ↔ entryLastB s = true := by
  unfold entryLastB EntryLast
  cases h : s.tokens.back? with
  | none => simp
  | some t =>
    constructor
    · rintro ⟨t', ht, hv | hv | ⟨hv, hi⟩⟩ <;> (obtain rfl := Option.some.inj ht; simp_all)
    · intro hb
      refine ⟨t, rfl, ?_⟩
      cases hv : t.val <;> simp_all
end P165

namespace P166
def residueB (sc : ScannerState) : Bool := sc.directivesPresent || !(goOut sc.tokens.toList []).2.isEmpty
end P166

namespace P166
lemma residue_false {sc : ScannerState} (h : residueB sc = false) : ¬ OpenResidue sc := by
  simp only [residueB, Bool.or_eq_false_iff, Bool.not_eq_false', List.isEmpty_iff] at h
  rintro (hd | hp)
  · rw [h.1] at hd; cases hd
  · exact hp h.2
end P166

namespace P180
def nameOf (tk : YamlToken) : String := (((reprStr tk).splitOn " ").headD "").replace "L4YAML.YamlToken." ""
end P180

namespace P180
def armOf (pre post : ScannerState) : String :=
  if (post.tokens.toList.drop pre.tokens.size).all (fun x => x.val == YamlToken.placeholder) then "directive" else
  match post.tokens.toList.getLast?.map (·.val) with
  | none => "none"
  | some tk =>
    let n := nameOf tk
    if n == "documentStart" then "docStart" else if n == "documentEnd" then "docEnd"
    else if n == "blockEntry" then "dash" else if n == "key" then "question" else if n == "value" then "colon"
    else if n == "versionDirective" || n == "tagDirective" then "directive"
    else if ["anchor", "tag", "scalar", "alias"].contains n then "content" else "other:" ++ n
end P180

namespace P879s
lemma levelsOf_pend {s : ScannerState} {l : FrameLevel} (h : l ∈ levelsOf s) : l.pend = false := by
  unfold levelsOf at h
  obtain ⟨e, -, h⟩ := List.mem_flatMap.1 h
  unfold frameOf at h
  split at h <;> simp at h <;> rcases h with rfl | rfl <;> rfl
end P879s

namespace P191
def lv (s : ScannerState) : List (Nat × Bool) :=
  ((s.indents.toList.drop 1).reverse.map FrameLevel.ofEntry).map fun e => (e.width, e.isSeq)
end P191

namespace P205
def prepS (sc : ScannerState) : ScannerState :=
  match scanNextToken_preprocess sc with
  | .ok (some (p, _)) => p
  | _ => sc
end P205

namespace P205
lemma prepS_eq {sc s_prep : ScannerState} {c : Char}
    (h : scanNextToken_preprocess sc = .ok (some (s_prep, c))) : s_prep = prepS sc := by
  unfold prepS; rw [h]
end P205

namespace P214
def contS (p : ScannerState) (c : Char) : ScannerState :=
  match scanNextToken_dispatchContent (P146.ad p) c with
  | .ok s => s
  | _ => p
end P214

namespace P222
def indS (p : ScannerState) (c : Char) : ScannerState :=
  match scanNextToken_dispatchBlockIndicators (P146.ad p) c with
  | .ok (some s) => s
  | _ => p
end P222

namespace P272
def before (cs : List Char) (off : Nat) : List Char := Id.run do
  let mut acc : List Char := []
  let mut n := 0
  for c in cs do
    if n < off then
      acc := acc ++ [c]
      n := n + c.utf8Size
  return acc
end P272

namespace P272
def tabB (prep : ScannerState) : Bool :=
  let pre := before prep.input.toList prep.offset
  (pre.drop (pre.length - prep.col)).contains '\t'
end P272

namespace P274
def bump (m : List (String × Nat)) (k : String) : List (String × Nat) :=
  match m.find? (·.1 == k) with
  | some _ => m.map fun (a, n) => if a == k then (a, n+1) else (a, n)
  | none => m ++ [(k, 1)]
end P274

namespace P278
def owed (rows : List String) : List (String × Nat) := Id.run do
  let mut m : List (String × Nat) := []
  for s in rows do
    match (if (scan s).toOption.isSome then P107.stepsOf s else none) with
    | some sts =>
      let mut prev : Option (ScannerState × ScannerState) := none
      for (pre, post) in sts do
        if pre.flowLevel == 0 && post.flowLevel == 0 && P180.armOf pre post == "colon" then
          match scanNextToken_preprocess pre, prev with
          | .ok (some (prep, _)), some (p, q) =>
            let inh := prep.simpleKey.pos.offset != prep.offset && prep.simpleKey.possible &&
              !(match prep.explicitKeyLine with | some l => l != prep.line | none => false)
            if inh && p.flowLevel == 0 && q.flowLevel == 0 && P180.armOf p q == "content" then
              match scanNextToken_preprocess p with
              | .ok (some (pp, c)) =>
                let same := p.col != 0 && pp.col + p.offset == p.col + pp.offset
                let white := same || (decide (p.offset + pp.col ≤ pp.offset) && P272.tabB pp)
                let atLeft := decide ((pp.col : Int) ≤ pp.currentIndent)
                let top := match P191.lv pp with | (w, sq) :: _ => !sq && w == pp.col | [] => false
                let k := (if c == '*' || c == '|' || c == '>' then "node " else "") ++
                  (if q.line != pp.line then "line " else "") ++
                  (if decide (0 < p.offset) && P269.nodeLastB p then "fin " else "") ++
                  (if decide (0 ≤ p.currentIndent) && (atLeft || P272.tabB pp) then "under " else "") ++
                  (if c == '&' || c == '!' then "prop " else "") ++
                  (if p.col == 0 && !p.allowDirectives then "ls " else "") ++
                  (if white then "white " else "") ++
                  (if atLeft && top then "stay " else "") ++
                  (if atLeft && !top then "left " else "")
                m := P274.bump m (if k == "" then "none" else k)
              | _ => pure ()
          | _, _ => pure ()
        prev := some (pre, post)
    | none => pure ()
  return m
end P278

namespace P278
def noTabB (s : ScannerState) : Bool :=
  (List.range (s.input.toList.length + 1)).all fun k =>
    L4YAML.Proofs.CouplingBridge.listByteSize (s.input.toList.take k) != s.offset ||
      !((s.input.toList.take k).drop (k - s.col)).contains '\t'
end P278

namespace P278
lemma noTab_sound {s : ScannerState} (h : noTabB s = true) : ¬ LandingBehindTab s := by
  rintro ⟨pre, ws, rest, hi, hb, hl, ht⟩
  have hk := List.all_eq_true.mp h (pre ++ ws).length
    (List.mem_range.mpr (by rw [hi]; simp only [List.length_append]; omega))
  have htk : s.input.toList.take (pre ++ ws).length = pre ++ ws := by
    rw [hi]; exact List.take_left' rfl
  have hd : (pre ++ ws).drop ((pre ++ ws).length - s.col) = ws := by
    rw [← hl]; simp
  rw [htk, hd, hb] at hk
  simp at hk
  exact hk ht
end P278

namespace P278
def topB (s : ScannerState) : Bool :=
  match levelsOf s with
  | l :: _ => !l.isSeq && l.width == s.col
  | [] => false
end P278

namespace P278
def seqTopB (s : ScannerState) : Bool :=
  match levelsOf s with
  | a :: b :: _ => a == FrameLevel.seq s.col && b == FrameLevel.map s.col
  | _ => false
end P278

namespace P278
lemma seqTop_iff {s : ScannerState} : SeqTop s ↔ seqTopB s = true := by
  unfold seqTopB SeqTop
  constructor
  · rintro ⟨ks, h⟩; rw [h]; simp
  · intro h
    split at h
    · rename_i a b ks hl
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨ks, by rw [hl, h.1, h.2]⟩
    · cases h
end P278

namespace P278
lemma top_of {s : ScannerState} (h : topB s = true) :
    ∃ ks, levelsOf s = FrameLevel.map s.col :: ks := by
  unfold topB at h
  cases hl : levelsOf s with
  | nil => simp [hl] at h
  | cons l ks =>
    rw [hl] at h
    have hp := P879s.levelsOf_pend (s := s) (l := l) (by rw [hl]; simp)
    obtain ⟨w, q, pd⟩ := l
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
    exact ⟨ks, by cases hp; rw [← h.2, h.1]⟩
end P278

namespace P278
def propB (sc : ScannerState) : Bool :=
  match sc.tokens.back? with | some t => t.val.isNodeProperty | none => false
end P278

namespace P278
lemma prop_iff {sc : ScannerState} : PropLast sc ↔ propB sc = true := by
  unfold propB PropLast
  cases sc.tokens.back? with
  | none => simp
  | some t => simp
end P278

namespace P278
def clearB (sc s_prep s' : ScannerState) (c : Char) : Bool :=
  -- item 911: a property behind a property owes nothing (item 838 owed it at an open level's column)
  c != '|' && c != '>' &&
    s'.line == s_prep.line &&
    (sc.col == 0 || s_prep.col + sc.offset != sc.col + s_prep.offset) && noTabB s_prep &&
    ((topB s_prep || seqTopB s_prep) ||
      ((sc.offset == 0 || !P269.finLastB sc) && (sc.col != 0 || sc.allowDirectives) &&
        decide (s_prep.currentIndent < (s_prep.col : Int)))) &&
    !(s_prep.col == 0 && atDocumentBoundary s_prep)
end P278

namespace P278
lemma clear_sound {sp : SurfPos} {sc s_prep s' : ScannerState} {c : Char}
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h : clearB sc s_prep s' c = true) : ¬ KeyOwed sp sc s_prep s' c := by
  simp only [clearB, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq,
    Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h2, h3⟩, hl⟩, hw⟩, ht⟩, hr⟩, hnb⟩ := h
  exact not_keyOwed h_pre (L4YAML.Proofs.StreamAccum.notBoundary_of_col0 (fun h0 => by simpa [h0] using hnb)) ⟨h2, h3⟩ hl (.inl hw) (noTab_sound ht)
    (hr.imp (fun h => h.imp top_of seqTop_iff.mpr)
      fun ⟨⟨hf, hs⟩, hr⟩ => ⟨hf.imp id P269.not_finishedLast_of, hs, hr⟩) (fun _ => hw)
end P278

namespace P281
def propClearB (sc s_prep s' : ScannerState) (c : Char) : Bool :=
  c != '&' && c != '*' && c != '!' && c != '|' && c != '>' && s'.line == s_prep.line &&
    decide (s_prep.line ≤ sc.line) && sc.col != 0 && s_prep.offset != sc.offset
end P281

namespace P281
lemma propClear_sound {sc s_prep s' : ScannerState} {c : Char}
    (h : propClearB sc s_prep s' c = true) : ¬ PropOwed sc s_prep s' c := by
  simp only [propClearB, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, hl⟩, hc⟩, hz⟩, ho⟩ := h
  rintro (h | h | h | h | h | h | h | h | h)
  · exact h1 h
  · exact h2 h
  · exact h3 h
  · exact h4 h
  · exact h5 h
  · exact h hl
  · omega
  · exact hz h
  · exact ho h
end P281

namespace P281
def propLastB (sc : ScannerState) : Bool :=
  match sc.tokens.back? with
  | some t => (match t.val with | .anchor _ | .tag _ _ => true | _ => false)
  | none => false
end P281

namespace P285
def noRunTabB (sc s_prep : ScannerState) : Bool :=
  (List.range (sc.input.toList.length + 1)).all fun j =>
    (List.range (sc.input.toList.length + 1)).all fun k =>
      L4YAML.Proofs.CouplingBridge.listByteSize (sc.input.toList.take j) != sc.offset ||
        L4YAML.Proofs.CouplingBridge.listByteSize (sc.input.toList.take k) != s_prep.offset ||
        !((sc.input.toList.take k).drop j).contains '\t'
end P285

namespace P285
lemma noRunTab_sound {sc s_prep : ScannerState} (h : noRunTabB sc s_prep = true) : ¬ RunTab sc s_prep := by
  rintro ⟨pre, ws, rest, hi, hb, hb', ht⟩
  have hj := List.all_eq_true.mp h pre.length
    (List.mem_range.mpr (by rw [hi]; simp only [List.length_append]; omega))
  have hk := List.all_eq_true.mp hj (pre ++ ws).length
    (List.mem_range.mpr (by rw [hi]; simp only [List.length_append]; omega))
  have h1 : sc.input.toList.take pre.length = pre := by
    rw [hi, List.append_assoc]; exact List.take_left' rfl
  have h2 : sc.input.toList.take (pre ++ ws).length = pre ++ ws := by
    rw [hi]; exact List.take_left' rfl
  rw [h1, h2, hb, hb'] at hk
  simp at hk
  exact hk ht
end P285

namespace P285
def compactClearB (sc s_prep s' : ScannerState) (c : Char) : Bool :=
  c != '|' && c != '>' && s'.line == s_prep.line &&
    !sc.allowDirectives && P165.entryLastB sc && decide (s_prep.line ≤ sc.line) && noRunTabB sc s_prep &&
    !P278.topB s_prep && P278.noTabB s_prep &&
    (sc.offset == 0 || !P269.finLastB sc) && (sc.col != 0 || sc.allowDirectives) &&
    decide (s_prep.currentIndent < (s_prep.col : Int)) && !P278.seqTopB s_prep &&
    !(s_prep.col == 0 && atDocumentBoundary s_prep)
end P285

namespace P285
lemma not_top_of {s : ScannerState} (h : P278.topB s = false) :
    ¬ ∃ ks, levelsOf s = FrameLevel.map s.col :: ks := by
  rintro ⟨ks, hk⟩
  unfold P278.topB at h
  rw [hk] at h
  simp [FrameLevel.map] at h
end P285

namespace P285
lemma compactClear_sound {sp : SurfPos} {sc s_prep s' : ScannerState} {c : Char}
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h : compactClearB sc s_prep s' c = true) : ¬ KeyOwed sp sc s_prep s' c := by
  simp only [compactClearB, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq,
    Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h2, h3⟩, hl⟩, hd⟩, he⟩, hln⟩, hrt⟩, htop⟩, ht⟩, hf⟩, hs⟩, hr⟩, hst⟩, hnb⟩ := h
  exact not_keyOwed h_pre (L4YAML.Proofs.StreamAccum.notBoundary_of_col0 (fun h0 => by simpa [h0] using hnb)) ⟨h2, h3⟩ hl
    (.inr ⟨hd, P165.entryLast_iff_B.mpr he, hln, noRunTab_sound hrt, not_top_of htop⟩) (P278.noTab_sound ht)
    (.inr ⟨hf.imp id P269.not_finishedLast_of, hs, hr⟩)
    (fun h => by rw [P278.seqTop_iff.mp h] at hst; cases hst)
end P285

namespace P287
def okU (x : Except ScanError Unit) : Bool := match x with | .ok _ => true | _ => false
end P287

namespace P287
lemma okU_eq {x : Except ScanError Unit} (h : okU x = true) : x = .ok () := by
  cases x with
  | error e => simp [okU] at h
  | ok u => rfl
end P287

namespace P287
def okN {α : Type} (x : Except ScanError (Option α)) : Bool := match x with | .ok none => true | _ => false
end P287

namespace P287
lemma okN_eq {α : Type} {x : Except ScanError (Option α)} (h : okN x = true) : x = .ok none := by
  cases x with
  | error e => simp [okN] at h
  | ok o => cases o <;> simp [okN] at h ⊢
end P287

namespace P287
def preB (sc : ScannerState) (c : Char) : Bool :=
  match scanNextToken_preprocess sc with
  | .ok (some (_, c')) => c' == c
  | _ => false
end P287

namespace P287
lemma pre_of {sc : ScannerState} {c : Char} (h : preB sc c = true) :
    scanNextToken_preprocess sc = .ok (some (P205.prepS sc, c)) := by
  unfold preB at h
  unfold P205.prepS
  cases hx : scanNextToken_preprocess sc with
  | error e => simp [hx] at h
  | ok o =>
    cases o with
    | none => simp [hx] at h
    | some pc =>
      obtain ⟨p, c'⟩ := pc
      simp only [hx, beq_iff_eq] at h
      simp [h]
end P287

namespace P287
def gatesB (sc p : ScannerState) (c : Char) : Bool :=
  okU (scanNextToken_checkDanglingNode sc p) && okU (scanNextToken_checkFlowValueIndent sc p) &&
    okN (scanNextToken_dispatchStructural p c) && okU (scanNextToken_checkNoPendingDirectives p) &&
    okU (scanNextToken_checkBareDocument p) && okN (scanNextToken_dispatchFlowIndicators (P146.ad p) c)
end P287

namespace P287
lemma indicator_of_ok {sc p s' : ScannerState} {c : Char}
    (hp : scanNextToken_preprocess sc = .ok (some (p, c))) (hg : gatesB sc p c = true)
    (hn : okN (scanNextToken_dispatchBlockIndicators (P146.ad p) c) = false)
    (h_ok : scanNextToken sc = .ok (some s')) :
    scanNextToken_dispatchBlockIndicators (P146.ad p) c = .ok (some s') := by
  simp only [gatesB, Bool.and_eq_true] at hg
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hg
  unfold scanNextToken at h_ok
  unfold P146.ad at *
  simp only [bind, Except.bind, pure, Except.pure, hp, okU_eq h1, okU_eq h2, okN_eq h3, okU_eq h4, okU_eq h5,
    okN_eq h6] at h_ok
  cases hx : scanNextToken_dispatchBlockIndicators
      (if p.allowDirectives then { p with allowDirectives := false, documentEverStarted := true } else p) c with
  | error e => simp [hx] at h_ok
  | ok o =>
    cases o with
    | none => simp [hx, okN] at hn
    | some t => simp only [hx] at h_ok; simpa using h_ok
end P287

namespace P287
lemma content_of_ok {sc p s' : ScannerState} {c : Char}
    (hp : scanNextToken_preprocess sc = .ok (some (p, c))) (hg : gatesB sc p c = true)
    (h7 : okN (scanNextToken_dispatchBlockIndicators (P146.ad p) c) = true)
    (h8 : okU (scanNextToken_checkAdjacentValue (P146.ad p) c) = true)
    (h_ok : scanNextToken sc = .ok (some s')) :
    scanNextToken_dispatchContent (P146.ad p) c = .ok s' := by
  simp only [gatesB, Bool.and_eq_true] at hg
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hg
  unfold scanNextToken at h_ok
  unfold P146.ad at *
  simp only [bind, Except.bind, pure, Except.pure, hp, okU_eq h1, okU_eq h2, okN_eq h3, okU_eq h4, okU_eq h5,
    okN_eq h6, okN_eq h7, okU_eq h8] at h_ok
  cases hx : scanNextToken_dispatchContent
      (if p.allowDirectives then { p with allowDirectives := false, documentEverStarted := true } else p) c with
  | error e => simp [hx] at h_ok
  | ok t => simp only [hx] at h_ok; simpa using h_ok
end P287

namespace P287
def contentArmB (sc : ScannerState) (c : Char) : Bool :=
  let p := P205.prepS sc
  preB sc c && gatesB sc p c && okN (scanNextToken_dispatchBlockIndicators (P146.ad p) c) &&
    okU (scanNextToken_checkAdjacentValue (P146.ad p) c) && !p.directivesPresent &&
    ((P146.ad p).col != 0 || !atDocumentBoundary (P146.ad p))
end P287

namespace P287
lemma contentStep_of {sc s' : ScannerState} {c : Char} (h : contentArmB sc c = true)
    (h_ok : scanNextToken sc = .ok (some s')) :
    scanNextToken_preprocess sc = .ok (some (P205.prepS sc, c)) ∧ ContentStep (P205.prepS sc) s' c ∧
      s' = P214.contS (P205.prepS sc) c := by
  simp only [contentArmB, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨hp, hg⟩, h7⟩, h8⟩, hd⟩, hb⟩ := h
  have hc := content_of_ok (pre_of hp) hg h7 h8 h_ok
  refine ⟨pre_of hp, ⟨hd, fun h0 => hb.resolve_left (fun h => h h0), hc⟩, ?_⟩
  unfold P214.contS; rw [hc]
end P287

namespace P287
def indicatorArmB (sc : ScannerState) (c : Char) : Bool :=
  let p := P205.prepS sc
  preB sc c && gatesB sc p c && !okN (scanNextToken_dispatchBlockIndicators (P146.ad p) c) &&
    !p.directivesPresent
end P287

namespace P287
lemma indicatorStep_of {sc s' : ScannerState} {c : Char} (h : indicatorArmB sc c = true)
    (h_ok : scanNextToken sc = .ok (some s')) :
    scanNextToken_preprocess sc = .ok (some (P205.prepS sc, c)) ∧ IndicatorStep (P205.prepS sc) s' c ∧
      s' = P222.indS (P205.prepS sc) c := by
  simp only [indicatorArmB, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨hp, hg⟩, h7⟩, hd⟩ := h
  have hc := indicator_of_ok (pre_of hp) hg h7 h_ok
  refine ⟨pre_of hp, ⟨hd, hc⟩, ?_⟩
  unfold P222.indS; rw [hc]
end P287

namespace P287
def isPh (t : Positioned YamlToken) : Bool := match t.val with | .placeholder => true | _ => false
end P287

namespace P287
def fullB (sc : ScannerState) : Bool :=
  match sc.tokens.toList.reverse with
  | _ :: rest => (match rest.dropWhile isPh with | t₁ :: _ => t₁.val.isNodeProperty | [] => false)
  | [] => false
end P287

namespace P287
def anchorLastB (sc : ScannerState) : Bool :=
  match sc.tokens.back? with | some t => t.val.isAnchorProperty | none => false
end P287

namespace P287
def tagLastB (sc : ScannerState) : Bool :=
  match sc.tokens.back? with | some t => t.val.isTagProperty | none => false
end P287

namespace P287
lemma dropWhile_ph {t : Positioned YamlToken} {r : List (Positioned YamlToken)} (ht : isPh t = false) :
    ∀ mid : List (Positioned YamlToken), (∀ m ∈ mid, isPh m = true) → (mid ++ t :: r).dropWhile isPh = t :: r
  | [], _ => by simp [ht]
  | m :: mid, h => by
    simp only [List.cons_append, List.dropWhile, h m (by simp)]
    exact dropWhile_ph ht mid fun x hx => h x (by simp [hx])
end P287

namespace P287
lemma full_sound {sc : ScannerState} (h : PropFull sc) : fullB sc = true := by
  obtain ⟨ts, t₁, mid, t₂, htl, h1, -, hm⟩ := h
  have hr : sc.tokens.toList.reverse = t₂ :: (mid.reverse ++ t₁ :: ts.reverse) := by rw [htl]; simp
  have h1' : isPh t₁ = false := by
    unfold isPh; cases hv : t₁.val <;> simp_all [YamlToken.isNodeProperty]
  unfold fullB
  rw [hr]
  simp only
  rw [dropWhile_ph h1' mid.reverse (fun m hm' => by
    unfold isPh; rw [hm m (by simpa using hm')])]
  exact h1
end P287

namespace P287
def propMoreB (sc : ScannerState) (c : Char) : Bool :=
  c != '*' && !fullB sc && !(c == '&' && anchorLastB sc) && !(c == '!' && tagLastB sc)
end P287

namespace P287
def crossedPropB (p : ScannerState) : Bool :=
  (match prevRealIdx? p.tokens p.tokens.size with
    | some i => p.tokens[i]!.val.isNodeProperty && decide (p.tokens[i]!.pos.line < p.line)
    | none => false) && (runLineCrossPos? p.tokens).isNone
end P287

namespace P287
lemma crossedProp_of {p : ScannerState} (h : crossedPropB p = true) : CrossedProp p := by
  simp only [crossedPropB, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, h2⟩
  split at h1
  · rename_i i hi
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact ⟨i, hi, h1.1, h1.2⟩
  · cases h1
end P287

namespace P287
def stayRunB (p : ScannerState) : Bool :=
  match prevRealIdx? p.tokens p.tokens.size, trailingNodeRun? p.tokens with
  | some i, some (st, _) => p.tokens[i]!.val.isNodeProperty &&
      p.indents.any fun e => e.column == (p.tokens[st]!.pos.col : Int)
  | _, _ => false
end P287

namespace P287
lemma stayRun_of {p : ScannerState} (h : stayRunB p = true) : StayRun p := by
  unfold stayRunB at h
  split at h
  · rename_i i st pred hi hr
    simp only [Bool.and_eq_true] at h
    exact ⟨i, st, pred, hi, h.1, hr, h.2⟩
  · cases h
end P287

namespace P287
def propDupB (sc p : ScannerState) (c : Char) : Bool :=
  !sc.allowDirectives && match prevRealIdx? p.tokens p.tokens.size with
    | some k => (c == '&' && p.tokens[k]!.val.isAnchorProperty) || (c == '!' && p.tokens[k]!.val.isTagProperty)
    | none => false
end P287

namespace P287
lemma propDup_of {sc p : ScannerState} {c : Char} (h : propDupB sc p c = true) : PropDup sc p c := by
  simp only [propDupB, Bool.and_eq_true, Bool.not_eq_true'] at h
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  split at h2
  · rename_i k hk
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h2
    exact ⟨k, hk, h2⟩
  · cases h2
end P287

namespace P287
def realPrevB (p : ScannerState) : Bool :=
  match prevRealIdx? p.tokens p.tokens.size with
  | some i => !p.tokens[i]!.val.isNodeProperty
  | none => false
end P287

namespace P287
lemma realPrev_of {p : ScannerState} (h : realPrevB p = true) : RealPrev p := by
  unfold realPrevB at h
  split at h
  · rename_i i hi
    exact ⟨i, hi, by simpa using h⟩
  · cases h
end P287

namespace P287
def openPropB (p : ScannerState) : Bool :=
  (match prevRealIdx? p.tokens p.tokens.size with
    | some k => p.tokens[k]!.val.isNodeProperty
    | none => false) && !p.simpleKeyAllowed && (danglingNodePos? p).isSome
end P287

namespace P287
lemma openProp_of {p : ScannerState} (h : openPropB p = true) : PropOpen p := by
  simp only [openPropB, Bool.and_eq_true, Bool.not_eq_true'] at h
  refine ⟨?_, h.1.2, fun hn => by rw [hn] at h; exact absurd h.2 (by decide)⟩
  have h1 := h.1.1
  split at h1
  · rename_i k hk; exact ⟨k, hk, h1⟩
  · cases h1
end P287

namespace P287
def contentClearB (sc p : ScannerState) (c : Char) : Bool :=
  if decide (p.currentIndent < (p.col : Int)) then
    -- item 769: a body behind a property run that starts at an open level's column
    -- item 837: a property behind a property of its own kind
    !(p.col == 0 && atDocumentBoundary p) &&
    -- item 917: a node behind a property the scanner reads as dangling
    ((stayRunB p && c != '&' && c != '!' && !sc.allowDirectives) || propDupB sc p c ||
    (openPropB p && !sc.allowDirectives) ||
    ((sc.offset == 0 || !P269.finLastB sc) &&
      ((c != '&' && c != '!' && c != '*') || !P281.propLastB sc || propMoreB sc c) &&
      -- item 857: off the park's line start an under-run's tab is §6.1's
      (((sc.col != 0 || decide (sc.currentIndent < 0)) && p.peek? != some '#') || P278.noTabB p)))
  else
    -- item 769: a property behind a real token parks as the scanner's dangling node
    -- item 911: so a property behind a property of an earlier line
    -- item 912: the real token read behind the preprocess, so behind a dedent's `blockEnd`
    !sc.allowDirectives && (realPrevB p || crossedPropB p) &&
      p.indents.any fun e => e.column == (p.col : Int)
end P287

namespace P287
lemma contentClear_sound {sp : SurfPos} {sc p : ScannerState} {c : Char}
    (hp : scanNextToken_preprocess sc = .ok (some (p, c))) (h : contentClearB sc p c = true) :
    ¬ ContentOwed sp sc p c := by
  unfold contentClearB at h
  split at h
  · rename_i hr
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq,
      Bool.not_eq_true', decide_eq_true_eq] at h hr
    obtain ⟨hnb, h⟩ := h
    have hm := floor_of_right hp (L4YAML.Proofs.StreamAccum.notBoundary_of_col0 (fun h0 => by simpa [h0] using hnb)) hr
    rintro (⟨-, hres, hsb, hpd, hpo⟩ | ⟨hl, -⟩)
    rotate_left
    · omega
    rcases h with ((⟨⟨⟨hs1, hs2⟩, hs3⟩, hs4⟩ | hd) | ho) | h
    · exact hsb ⟨stayRun_of hs1, hs2, hs3, hs4⟩
    · exact hpd (propDup_of hd)
    · exact hpo ⟨openProp_of ho.1, ho.2⟩
    obtain ⟨⟨hf, h1⟩, ht⟩ := h
    rcases hres with ⟨_, _, _, _, _, h_off, h_last⟩ | hu | ⟨hc, ⟨t, ht', hv⟩, hm'⟩
    · rcases hf with hf | hf
      · omega
      · exact P269.not_finishedLast_of hf h_last
    · rcases ht with ⟨hc0, hpk⟩ | ht
      · have := hu.col hp (fun e => hpk (by rw [L4YAML.Proofs.StreamAccum.preprocess_some_peek hp, e])) (hc0.imp (fun h => by omega) id)
        omega
      rcases hu.landing (L4YAML.Proofs.TabIndentBridge.preprocess_input hp) with hu | hu
      · omega
      · exact P278.noTab_sound ht hu
    · rcases h1 with (⟨⟨h1, h2⟩, h3⟩ | h1) | h1
      · rcases hc with hc | hc | hc
        · exact h1 hc
        · exact h2 hc
        · exact h3 hc
      · unfold P281.propLastB at h1
        rw [ht'] at h1
        cases hv' : t.val <;> simp_all [YamlToken.isNodeProperty]
      · simp only [propMoreB, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', Bool.and_eq_false_iff,
          beq_eq_false_iff_ne] at h1
        obtain ⟨⟨⟨hs, hfull⟩, han⟩, htg⟩ := h1
        rcases hm' with hx | hx | ⟨hx, t', hb, hv'⟩ | ⟨hx, t', hb, hv'⟩ | hx | hx
        · exact hs hx
        · rw [full_sound hx] at hfull; cases hfull
        · rcases han with han | han
          · exact han hx
          · simp only [anchorLastB, hb, hv'] at han; cases han
        · rcases htg with htg | htg
          · exact htg hx
          · simp only [tagLastB, hb, hv'] at htg; cases htg
        · omega
        · rcases ht with ⟨hc0, hpk⟩ | ht
          · have := hx.col hp (fun e => hpk (by rw [L4YAML.Proofs.StreamAccum.preprocess_some_peek hp, e])) (hc0.imp (fun h => by omega) id)
            omega
          rcases hx.landing (L4YAML.Proofs.TabIndentBridge.preprocess_input hp) with hu | hu
          · omega
          · exact P278.noTab_sound ht hu
  · rename_i hr
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq] at h hr
    obtain ⟨⟨hd, hn⟩, ha⟩ := h
    rintro (⟨hl, -⟩ | ⟨-, hd' | ⟨hn', hx'⟩ | ha'⟩)
    · exact hr hl
    · rw [hd] at hd'; cases hd'
    · rcases hn with hn | hn
      · exact hn' (realPrev_of hn)
      · exact hx' (crossedProp_of hn)
    · rw [ha] at ha'; cases ha'
end P287

namespace P287
def keyColonB (sc : ScannerState) : Bool :=
  preB sc ':' && (let p := P205.prepS sc
    p.simpleKey.pos.offset != p.offset && p.simpleKey.possible &&
      (match p.explicitKeyLine with | some l => l == p.line || p.simpleKey.pos.line != l | none => true) &&
      (match scanNextToken_dispatchBlockIndicators (P146.ad p) ':' with | .ok (some _) => true | _ => false))
end P287

namespace P287
lemma colonKey_of_noColon {sp : SurfPos} {sc : ScannerState} (h : keyColonB sc = false) : ColonKey sp sc :=
  fun s_prep _ hp hi => by
    have he := P205.prepS_eq hp
    have hpre : preB sc ':' = true := by unfold preB; rw [hp]; simp
    simp only [keyColonB, hpre, Bool.true_and, ← he, Bool.and_eq_false_iff, bne_eq_false_iff_eq] at h
    rcases h with ((h | h) | h) | h
    rotate_left 3
    · have h2 := hi.2
      unfold P146.ad at h
      rw [h2] at h
      cases h
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · refine .inr (.inr (.inr (.inr ?_)))
      cases hl : s_prep.explicitKeyLine with
      | none => rw [hl] at h; cases h
      | some l =>
        rw [hl] at h
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq, bne_eq_false_iff_eq] at h
        exact ⟨l, rfl, h.1, h.2⟩
end P287

namespace P287
def markS (p : ScannerState) : ScannerState :=
  if atDocumentStart p then scanDocumentStart p else
    match scanDocumentEnd p with
    | .ok t => t
    | _ => p
end P287

namespace P287
def markerArmB (sc : ScannerState) (c : Char) : Bool :=
  let p := P205.prepS sc
  preB sc c && okU (scanNextToken_checkDanglingNode sc p) && okU (scanNextToken_checkFlowValueIndent sc p) &&
    !p.inFlow && p.col == 0 &&
    (atDocumentStart p || (atDocumentEnd p && (match scanDocumentEnd p with | .ok _ => true | _ => false)))
end P287

namespace P287
lemma markerStep_of {sc s' : ScannerState} {c : Char} (h : markerArmB sc c = true)
    (h_ok : scanNextToken sc = .ok (some s')) :
    scanNextToken_preprocess sc = .ok (some (P205.prepS sc, c)) ∧ MarkerStep (P205.prepS sc) s' ∧
      s' = markS (P205.prepS sc) := by
  simp only [markerArmB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hp, h1⟩, h2⟩, hf⟩, h0⟩, hm⟩ := h
  refine ⟨pre_of hp, ?_⟩
  unfold scanNextToken at h_ok
  simp only [bind, Except.bind, pure, Except.pure, pre_of hp, okU_eq h1, okU_eq h2,
    scanNextToken_dispatchStructural, hf, h0, Bool.false_and, Bool.and_false, Bool.true_and, beq_self_eq_true,
    Bool.false_eq_true, ite_false] at h_ok
  unfold markS
  rcases hm with hm | ⟨hm, he⟩
  · simp only [hm, ite_true] at h_ok ⊢
    have : s' = scanDocumentStart (P205.prepS sc) := by simpa using h_ok.symm
    exact ⟨.inl ⟨hm, this⟩, this⟩
  · by_cases hs : atDocumentStart (P205.prepS sc) = true
    · simp only [hs, ite_true] at h_ok ⊢
      have : s' = scanDocumentStart (P205.prepS sc) := by simpa using h_ok.symm
      exact ⟨.inl ⟨hs, this⟩, this⟩
    · simp only [hs, hm, ite_true, ite_false, Bool.false_eq_true] at h_ok ⊢
      cases hx : scanDocumentEnd (P205.prepS sc) with
      | error e => rw [hx] at he; cases he
      | ok t =>
        simp only [hx] at h_ok ⊢
        have : s' = t := by simpa using h_ok.symm
        exact ⟨.inr ⟨hm, by rw [this, hx]⟩, this⟩
end P287

namespace P287
def nextIsSepB (s : ScannerState) : Bool :=
  match s.peek? with
  | none => true
  | some ch => L4YAML.CharPredicates.isBlankBool ch || ch == ',' || ch == ']' || ch == '}' ||
      (ch == ':' && (match s.peekAt? 1 with
        | none => true
        | some n => L4YAML.CharPredicates.isBlankBool n || (s.inFlow && (n == ',' || n == ']' || n == '}'))))
end P287

namespace P287
lemma nextIsSep_of {sc : ScannerState} (h : L4YAML.Proofs.StreamAccum.NextIsSep sc) : nextIsSepB sc = true := by
  unfold L4YAML.Proofs.StreamAccum.NextIsSep at h
  unfold nextIsSepB
  split
  · rfl
  · rename_i ch hpk; rw [hpk] at h
    rcases h with h | ⟨rfl, h⟩
    · simp only [Bool.or_eq_true]; exact .inl (by simpa using h)
    · cases hq : sc.peekAt? 1 <;> simp_all
end P287

namespace P287
def baseB (sc : ScannerState) : Bool := decide (sc.currentIndent < 0) && !P281.propLastB sc
end P287

namespace P287
lemma base_of {sc : ScannerState} (h : baseB sc = true) :
    ¬ (1 ≤ L4YAML.Proofs.PreprocessIndentStable.minContentIndentOf sc ∨ PropLast sc) := by
  unfold baseB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  rintro (hm | ⟨t, ht, hp⟩)
  · unfold L4YAML.Proofs.PreprocessIndentStable.minContentIndentOf at hm; omega
  · have h2 := h.2
    unfold P281.propLastB at h2
    rw [ht] at h2
    cases hv : t.val <;> simp_all [YamlToken.isNodeProperty]
end P287

namespace P287
def keyAtLevelB (sc : ScannerState) : Bool :=
  match levelsOf sc with | l :: _ => decide (sc.simpleKey.pos.col ≤ l.width) | [] => false
end P287

namespace P287
lemma not_keyFrames0 {sp : SurfPos} {sc : ScannerState} {pr : Bool} (h : keyAtLevelB sc = true) :
    ¬ TKeyFrames0 pr sp sc := by
  rintro ⟨-, hw⟩
  unfold keyAtLevelB at h
  split at h
  · rename_i l ks hlv
    have := hw l ks hlv
    simp only [decide_eq_true_eq] at h
    omega
  · cases h
end P287

namespace P287
def colonClearB (sc p : ScannerState) : Bool :=
  if decide (p.currentIndent < (p.col : Int)) then
    ((p.simpleKey.pos.offset != p.offset && p.simpleKey.possible) ||
        ((sc.offset == 0 || !P269.finLastB sc) &&
          (P165.entryLastB sc || sc.col == 0 || p.col + sc.offset != sc.col + p.offset))) &&
      (match p.explicitKeyLine with
        | some l => l == p.line || ((p.simpleKey.pos.offset != p.offset || emptyKeyNested p) &&
            p.simpleKey.possible && p.simpleKey.pos.line != l)
        | none => true) &&
      (decide (p.currentIndent < (p.simpleKey.pos.col : Int)) || keyAtLevelB sc ||
        p.simpleKey.pos.offset == p.offset) &&
      ((match levelsOf sc with
          | l :: ks => l != FrameLevel.map sc.simpleKey.pos.col &&
            !(l == FrameLevel.seq sc.simpleKey.pos.col &&
              (match ks with | m :: _ => m == FrameLevel.map sc.simpleKey.pos.col | [] => false))
          | [] => true) ||
        decide ((p.simpleKey.pos.col : Int) = p.currentIndent) || !sc.simpleKey.possible ||
        p.simpleKey.pos.offset == p.offset) &&
      (p.simpleKey.pos.offset == p.offset || decide (p.offset < sc.offset + p.col)) else
    (match levelsOf p with
      | l :: ks => l == FrameLevel.map p.col ||
        (l == FrameLevel.seq p.col && (match ks with | m :: _ => m == FrameLevel.map p.col | [] => false))
      | [] => false) &&
      (sc.col == 0 || p.col + sc.offset != sc.col + p.offset)
end P287

namespace P287
lemma colonClear_sound {sp : SurfPos} {sc p : ScannerState}
    (hp : scanNextToken_preprocess sc = .ok (some (p, ':'))) (h : colonClearB sc p = true) :
    ¬ ColonOwed sp sc p := by
  have h_in := L4YAML.Proofs.TabIndentBridge.preprocess_input hp
  unfold colonClearB at h
  split at h
  · rename_i hr
    simp only [decide_eq_true_eq] at hr
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq,
      beq_iff_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨h1, h4⟩, h5⟩, h6⟩, h7⟩ := h
    rintro (⟨hl, -⟩ | ⟨-, ⟨hr', hg⟩ | ⟨l, hl, hne, hcl⟩ | ⟨⟨_, hKF⟩, hoff, h⟩ |
      ⟨⟨_, ks, ⟨_, _, _, _, _, _, _, _, -, -, -, -, -, -, -, hpos, -⟩, hlv⟩, hoff, hst⟩ | ⟨hne, h⟩⟩)
    · omega
    · rcases h1 with ⟨h1, h2⟩ | ⟨hf, hs⟩
      · rcases hg with h | h
        · exact h1 h
        · rw [h] at h2; cases h2
      · rcases hr' with ⟨_, _, _, _, _, h_off, h_last⟩ | ⟨h_e, hrun⟩
        · rcases hf with hf | hf
          · omega
          · exact P269.not_finishedLast_of hf h_last
        · obtain ⟨hr1, hr2⟩ := stayRun_offsets hrun h_in
          rcases hs with (hs | hs) | hs
          · exact h_e (P165.entryLast_iff_B.mpr hs)
          · exact hr1 hs
          · exact hs hr2
    · rw [hl] at h4
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h4
      rcases h4 with h4 | ⟨⟨h4a, h4b⟩, h4c⟩
      · exact hne h4
      · rcases hcl with hcl | hcl | hcl
        · rcases h4a with h4a | h4a
          · exact h4a hcl.1
          · rw [hcl.2] at h4a; cases h4a
        · rw [hcl] at h4b; cases h4b
        · exact h4c hcl
    · rcases h5 with (h5 | h5) | h5
      · exact h h5
      · exact not_keyFrames0 h5 hKF
      · exact hoff h5
    · rcases h6 with ((h6 | h6) | h6) | h6
      · rcases hlv with hlv | hlv <;> (rw [hlv] at h6; simp at h6)
      · exact hst h6
      · rw [hpos] at h6; cases h6
      · exact hoff h6
    · rcases h7 with h7 | h7
      · exact hne h7
      · have := h.offset_le h_in; omega
  · rename_i hr
    simp only [decide_eq_true_eq] at hr
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, Bool.not_eq_true'] at h
    obtain ⟨ht, hw⟩ := h
    have h_run : ¬ ∃ sp_scan sp_prep, L4YAML.Proofs.CouplingBridge.ScannerSurfCorr sc sp_scan ∧
        L4YAML.Proofs.CouplingBridge.ScannerSurfCorr p sp_prep ∧
        GStar SSWhite sp_scan sp_prep ∧ sp_scan.col ≠ 0 := fun hrun => by
      obtain ⟨h1, h2⟩ := stayRun_offsets hrun h_in
      rcases hw with hw | hw
      · exact h1 hw
      · exact hw h2
    rintro (⟨-, hrun | hno⟩ | ⟨hlt, -⟩)
    · exact h_run hrun
    · apply hno
      split at ht
      · rename_i l ks hlv
        simp only [Bool.or_eq_true, Bool.and_eq_true] at ht
        rcases ht with ht | ⟨ht, hm⟩
        · exact ⟨ks, .inl (by rw [hlv, eq_of_beq ht])⟩
        · split at hm
          · rename_i m ks'; exact ⟨ks', .inr (by rw [hlv, eq_of_beq ht, eq_of_beq hm])⟩
          · cases hm
      · cases ht
    · exact hr hlt
end P287

namespace P287
def owedClearB (sc p : ScannerState) (c : Char) : Bool :=
  if decide (p.currentIndent < (p.col : Int)) then
    (sc.offset == 0 || !P269.finLastB sc) &&
      (sc.needIndentCheck || !nextIsSepB sc || P269.nodeLastB sc || P165.entryLastB sc || baseB sc ||
        sc.col == 0 || p.col + sc.offset != sc.col + p.offset) else
    ((match levelsOf p with
        | l :: ks => l == ({ width := p.col, isSeq := c == '-' } : FrameLevel) ||
          (c == '?' && l == FrameLevel.seq p.col &&
            (match ks with | m :: _ => m == FrameLevel.map p.col | [] => false))
        | [] => false) &&
      (sc.col == 0 || p.col + sc.offset != sc.col + p.offset)) ||
    -- item 729: the sequence at its key's column, `SeqAtResidue` refuted
    (c == '-' && decide (sc.currentIndent ≤ p.currentIndent) &&
      (match levelsOf p with | l :: _ => l == FrameLevel.map p.col | [] => false) &&
      !P269.nodeLastB sc && !P278.propB sc && !P269.dashLeftB sc p.col &&
      (sc.col == 0 || p.col + sc.offset != sc.col + p.offset))
end P287

namespace P287
lemma owedClear_sound {sp : SurfPos} {sc p : ScannerState} {c : Char}
    (hp : scanNextToken_preprocess sc = .ok (some (p, c))) (h : owedClearB sc p c = true) :
    ¬ IndicatorOwed sp sc p c := by
  unfold owedClearB at h
  split at h
  · rename_i hr
    simp only [decide_eq_true_eq] at hr
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, Bool.not_eq_true'] at h
    obtain ⟨hf, hs⟩ := h
    rintro (⟨-, ⟨_, _, _, _, _, h_off, h_last⟩ | ⟨⟨_, _, _, _, _, -, -, -, h_floor, h_sep, h_nl⟩, h_ent, h_m, hrun⟩⟩ | ⟨hl, -⟩)
    · rcases hf with hf | hf
      · omega
      · exact P269.not_finishedLast_of hf h_last
    · obtain ⟨h1, h2⟩ := stayRun_offsets hrun (L4YAML.Proofs.TabIndentBridge.preprocess_input hp)
      rcases hs with (((((hs | hs) | hs) | hs) | hs) | hs) | hs
      · rw [h_floor.1] at hs; cases hs
      · rw [nextIsSep_of h_sep] at hs; cases hs
      · exact h_nl (P269.nodeLast_of hs)
      · exact h_ent (P165.entryLast_iff_B.mpr hs)
      · exact base_of hs h_m
      · exact h1 hs
      · exact hs h2
    · omega
  · rename_i hr
    simp only [decide_eq_true_eq] at hr
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, Bool.not_eq_true'] at h
    rcases h with ⟨ht, hw⟩ | ⟨⟨⟨⟨⟨⟨hc, hkeep⟩, hm⟩, hnl⟩, hpl⟩, hcol⟩, hw⟩
    · have htop : ∃ ks, StayTop p c ks := by
        split at ht
        · rename_i l ks hlv
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ht
          rcases ht with ht | ⟨⟨hc, ht⟩, hm⟩
          · exact ⟨ks, .inl (by rw [hlv, ht])⟩
          · split at hm
            · rename_i m ks'; exact ⟨ks', .inr ⟨hc, by rw [hlv, ht, eq_of_beq hm]⟩⟩
            · cases hm
        · cases ht
      have hns : ¬ SeqAt sc p c := by
        rintro ⟨rfl, -, ks', hk'⟩
        obtain ⟨ks, hk | ⟨hc, -⟩⟩ := htop
        · rw [hk] at hk'
          exact absurd (congrArg FrameLevel.isSeq (List.cons.inj hk').1) (by simp)
        · cases hc
      rintro (⟨hlt, -⟩ | ⟨-, ⟨hno, -⟩ | ⟨-, hrun⟩ | ⟨hsa, -⟩⟩)
      · exact hr hlt
      · exact hno htop
      · obtain ⟨h1, h2⟩ := stayRun_offsets hrun (L4YAML.Proofs.TabIndentBridge.preprocess_input hp)
        rcases hw with hw | hw
        · exact h1 hw
        · exact hw h2
      · exact hns hsa
    · subst hc
      have hkeep := of_decide_eq_true hkeep
      have hmap : ∃ ks, levelsOf p = FrameLevel.map p.col :: ks := by
        split at hm
        · rename_i l ks hlv; exact ⟨ks, by rw [hlv, eq_of_beq hm]⟩
        · cases hm
      have hsa : SeqAt sc p '-' := ⟨rfl, hkeep, hmap⟩
      rintro (⟨hlt, -⟩ | ⟨-, ⟨-, hns⟩ | ⟨⟨ks', hk'⟩, -⟩ | ⟨-, h_last | h_pl | h_col | hrun⟩⟩)
      · exact hr hlt
      · exact hns hsa
      · obtain ⟨ks, hk⟩ := hmap
        rcases hk' with hk' | ⟨hc, -⟩
        · rw [hk] at hk'
          exact absurd (congrArg FrameLevel.isSeq (List.cons.inj hk').1) (by simp)
        · cases hc
      · exact P269.not_nodeLast_of hnl h_last
      · rw [P278.prop_iff, hpl] at h_pl; cases h_pl
      · exact P269.not_dashLeft_of hcol h_col
      · obtain ⟨h1, h2⟩ := stayRun_offsets hrun (L4YAML.Proofs.TabIndentBridge.preprocess_input hp)
        rcases hw with hw | hw
        · exact h1 hw
        · exact hw h2
end P287

namespace P287
def directiveArmB (sc : ScannerState) (c : Char) : Bool :=
  let p := P205.prepS sc
  preB sc c && c == '%' && okU (scanNextToken_checkDanglingNode sc p) &&
    okU (scanNextToken_checkFlowValueIndent sc p) && !p.inFlow && p.col == 0 &&
    !atDocumentStart p && !atDocumentEnd p
end P287

namespace P287
lemma directiveStep_of {sc s' : ScannerState} {c : Char} (h : directiveArmB sc c = true)
    (h_ok : scanNextToken sc = .ok (some s')) :
    scanNextToken_preprocess sc = .ok (some (P205.prepS sc, '%')) ∧ (P205.prepS sc).col = 0 ∧
      scanDirective (P205.prepS sc) = .ok s' := by
  simp only [directiveArmB, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hp, rfl⟩, h1⟩, h2⟩, hf⟩, h0⟩, hs⟩, he⟩ := h
  refine ⟨pre_of hp, h0, ?_⟩
  unfold scanNextToken at h_ok
  simp only [bind, Except.bind, pure, Except.pure, pre_of hp, okU_eq h1, okU_eq h2,
    scanNextToken_dispatchStructural, hf, h0, hs, he, Bool.false_and, Bool.and_false, Bool.true_and,
    beq_self_eq_true, Bool.false_eq_true, ite_false, ite_true] at h_ok
  cases hx : scanDirective (P205.prepS sc) with
  | error e => rw [hx] at h_ok; simp at h_ok
  | ok t =>
    rw [hx] at h_ok
    have : s' = t := by simpa using h_ok.symm
    rw [this]
end P287

namespace P287
def RefuteObl (input : String) (sc s' : ScannerState) : Prop :=
  (∀ s_prep, scanNextToken_preprocess sc = .ok (some (s_prep, '%')) → s_prep.col = 0 → DirectiveGate s_prep →
      scanDirective s_prep = .ok s' → ¬ (s'.col = 0 ∧ s'.simpleKeyAllowed = false)) ∧
    (∀ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) → BlockGate s_prep c →
      scanNextToken_dispatchBlockIndicators (adOf s_prep) c = .ok none → ContentStep s_prep s' c →
      ¬ ContentOwed ⟨input.toList, 0⟩ sc s_prep c) ∧
    (∀ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) → BlockGate s_prep c →
      IndicatorStep s_prep s' c → c = '-' ∨ c = '?' → ¬ IndicatorOwed ⟨input.toList, 0⟩ sc s_prep c) ∧
    (∀ s_prep, scanNextToken_preprocess sc = .ok (some (s_prep, ':')) → BlockGate s_prep ':' →
      IndicatorStep s_prep s' ':' → ¬ ColonOwed ⟨input.toList, 0⟩ sc s_prep)
end P287

namespace P287
lemma pre_inj {sc p p' : ScannerState} {c c' : Char}
    (h : scanNextToken_preprocess sc = .ok (some (p, c)))
    (h' : scanNextToken_preprocess sc = .ok (some (p', c'))) : p' = p ∧ c' = c := by
  rw [h] at h'; cases h'; exact ⟨rfl, rfl⟩
end P287

namespace P287
lemma gate_structural {sc p : ScannerState} {c : Char} (hg : gatesB sc p c = true) :
    scanNextToken_dispatchStructural p c = .ok none := by
  simp only [gatesB, Bool.and_eq_true] at hg
  exact okN_eq hg.1.1.1.2
end P287

namespace P287
lemma refute_content {input : String} {sc p s' : ScannerState} {c : Char}
    (hp : scanNextToken_preprocess sc = .ok (some (p, c)))
    (h3 : scanNextToken_dispatchStructural p c = .ok none)
    (h7 : scanNextToken_dispatchBlockIndicators (adOf p) c = .ok none)
    (hC : ¬ ContentOwed ⟨input.toList, 0⟩ sc p c) : RefuteObl input sc s' := by
  refine ⟨fun p' hp' hcol hg hsd => ?_, fun p' c' hp' _ _ _ => ?_, fun p' c' hp' _ hin _ => ?_,
    fun p' hp' _ hin => ?_⟩
  · obtain ⟨rfl, rfl⟩ := pre_inj hp' hp
    exact (structural_of_directive hcol hg hsd h3).elim
  · obtain ⟨rfl, rfl⟩ := pre_inj hp hp'
    exact hC
  · obtain ⟨rfl, rfl⟩ := pre_inj hp hp'
    have := hin.2; rw [h7] at this; cases this
  · obtain ⟨rfl, rfl⟩ := pre_inj hp' hp
    have := hin.2; rw [h7] at this; cases this
end P287

namespace P287
lemma refute_indicator {input : String} {sc p s' : ScannerState} {c : Char}
    (hp : scanNextToken_preprocess sc = .ok (some (p, c)))
    (h3 : scanNextToken_dispatchStructural p c = .ok none) (hi : IndicatorStep p s' c)
    (hI : c = '-' ∨ c = '?' → ¬ IndicatorOwed ⟨input.toList, 0⟩ sc p c)
    (hK : c = ':' → ¬ ColonOwed ⟨input.toList, 0⟩ sc p) : RefuteObl input sc s' := by
  refine ⟨fun p' hp' hcol hg hsd => ?_, fun p' c' hp' _ hn _ => ?_, fun p' c' hp' _ _ hc => ?_,
    fun p' hp' _ _ => ?_⟩
  · obtain ⟨rfl, rfl⟩ := pre_inj hp' hp
    exact (structural_of_directive hcol hg hsd h3).elim
  · obtain ⟨rfl, rfl⟩ := pre_inj hp hp'
    have := hi.2; rw [hn] at this; cases this
  · obtain ⟨rfl, rfl⟩ := pre_inj hp hp'
    exact hI hc
  · obtain ⟨rfl, rfl⟩ := pre_inj hp' hp
    exact hK rfl
end P287

namespace P287
lemma refute_marker {input : String} {sc p s' : ScannerState} {c : Char}
    (hp : scanNextToken_preprocess sc = .ok (some (p, c))) (hcol : p.col = 0)
    (hm : MarkerStep p s') : RefuteObl input sc s' := by
  have hb : atDocumentBoundary p = true := by
    unfold atDocumentBoundary
    rcases hm with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  have key : ∀ {p' c'}, scanNextToken_preprocess sc = .ok (some (p', c')) → BlockGate p' c' → False :=
    fun {p' c'} hp' hg => by
      obtain ⟨rfl, rfl⟩ := pre_inj hp hp'
      rw [structural_none_boundary hg.1 hcol] at hb; cases hb
  refine ⟨fun p' hp' _ hg _ => ?_, fun p' c' hp' hg _ _ => (key hp' hg).elim,
    fun p' c' hp' hg _ _ => (key hp' hg).elim, fun p' hp' hg _ => (key hp' hg).elim⟩
  obtain ⟨rfl, -⟩ := pre_inj hp hp'
  unfold atDocumentBoundary at hb
  rw [hg.1, hg.2] at hb; cases hb
end P287

namespace P287
lemma refute_directive {input : String} {sc p s' : ScannerState}
    (hp : scanNextToken_preprocess sc = .ok (some (p, '%'))) (hcol : p.col = 0) (hg : DirectiveGate p)
    (hsd : scanDirective p = .ok s') (hD : ¬ (s'.col = 0 ∧ s'.simpleKeyAllowed = false)) :
    RefuteObl input sc s' := by
  refine ⟨fun _ _ _ _ _ => hD, fun p' c' hp' hg' _ _ => ?_, fun p' c' hp' hg' _ _ => ?_,
    fun p' hp' _ _ => ?_⟩
  · obtain ⟨rfl, rfl⟩ := pre_inj hp hp'
    exact (structural_of_directive hcol hg hsd hg'.1).elim
  · obtain ⟨rfl, rfl⟩ := pre_inj hp hp'
    exact (structural_of_directive hcol hg hsd hg'.1).elim
  · exact absurd (pre_inj hp hp').2 (by decide)
end P287

namespace P287
def BlockObl (input : String) (sc s' : ScannerState) : Prop :=
    RefuteObl input sc s' ∧
    ((∀ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) → ContentStep s_prep s' c →
        KeyOwed ⟨input.toList, 0⟩ sc s_prep s' c ∧ (PropLast sc → PropOwed sc s_prep s' c)) →
      s'.simpleKeyAllowed = false → PropColonKey ⟨input.toList, 0⟩ s')
end P287

namespace P287
def keyOkB (s p t : ScannerState) (c : Char) : Bool :=
  t.simpleKeyAllowed || !keyColonB t ||
    (P278.clearB s p t c || P285.compactClearB s p t c ||
      -- item 759: a body over a line break whose key was saved at its start
      -- item 761: … or that stands on an implicit value's line
      (c != '&' && c != '*' && c != '!' && c != '|' && c != '>' && p.simpleKeyAllowed &&
        (t.line != p.line || p.implicitValueLine == some p.line ||
          -- item 765: … or at the top sequence level's column
          (match p.indents.back? with
            | some top => top.isSequence && top.column == (p.col : Int)
            | none => false)))) ||
    (P278.propB s && P281.propClearB s p t c)
end P287

namespace P287
def aheadB (t : ScannerState) : Bool :=
  !P278.propB t ||
    match scanNextToken_preprocess t, scanNextToken t with
    | .ok (some (p, c)), .ok (some u) => u.simpleKeyAllowed || !P281.propClearB t p u c || !keyColonB u
    | _, _ => true
end P287

namespace P287
lemma propOwed_of_B {sc p u : ScannerState} {c : Char} (h : P281.propClearB sc p u c = false) :
    PropOwed sc p u c := by
  unfold PropOwed
  by_cases h1 : c = '&'; · exact .inl h1
  by_cases h2 : c = '*'; · exact .inr (.inl h2)
  by_cases h3 : c = '!'; · exact .inr (.inr (.inl h3))
  by_cases h4 : c = '|'; · exact .inr (.inr (.inr (.inl h4)))
  by_cases h5 : c = '>'; · exact .inr (.inr (.inr (.inr (.inl h5))))
  by_cases h6 : u.line ≠ p.line; · exact .inr (.inr (.inr (.inr (.inr (.inl h6)))))
  by_cases h7 : sc.line < p.line; · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h7))))))
  by_cases h8 : sc.col = 0; · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h8)))))))
  by_cases h9 : p.offset = sc.offset; · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr h9)))))))
  have : P281.propClearB sc p u c = true := by
    simp only [P281.propClearB, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, by simpa using h6⟩, by omega⟩, h8⟩, h9⟩
  rw [this] at h; cases h
end P287

namespace P287
lemma ahead_sound {sp : SurfPos} {t : ScannerState} (h : aheadB t = true) : PropAheadFree sp t := by
  intro p c u hp _ hok hska hpl hno
  unfold aheadB at h
  rw [P278.prop_iff.mp hpl, hp, hok] at h
  simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.not_eq_true'] at h
  rcases h with (h | h) | h
  · rw [h] at hska; cases hska
  · exact absurd (propOwed_of_B h) hno
  · exact colonKey_of_noColon h
end P287

namespace P287
def propStepClearB (s : ScannerState) : Bool :=
  match scanNextToken_preprocess s with
  | .ok (some (_, c)) =>
    let p := P205.prepS s
    (c == '&' || c == '!') && contentArmB s c &&
      (P278.clearB s p (P214.contS p c) c || P285.compactClearB s p (P214.contS p c) c)
  | _ => false
end P287

namespace P287
def propRunClearB (s : ScannerState) : Bool :=
  match scanNextToken_preprocess s with
  | .ok (some (p, c)) =>
    (c == '&' || c == '!') && contentArmB s c && !decide (s.line < p.line) && s.col != 0 &&
      p.offset != s.offset && !fullB s && !(c == '&' && anchorLastB s) &&
      !(c == '!' && tagLastB s)
  | _ => false
end P287

namespace P287
lemma propRunClear_sound {s p : ScannerState} {c : Char}
    (hp : scanNextToken_preprocess s = .ok (some (p, c))) (h : propRunClearB s = true) :
    ¬ PropRunOwed s p c := by
  unfold propRunClearB at h
  rw [hp] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, bne_iff_ne, ne_eq,
    Bool.and_eq_false_iff, beq_eq_false_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨⟨-, hl⟩, hc0⟩, ho⟩, hf⟩, ha⟩, ht⟩ := h
  rintro (h | h | h | h | ⟨hx, t, hb, hv⟩ | ⟨hx, t, hb, hv⟩)
  · exact hl h
  · exact hc0 h
  · exact ho h
  · rw [full_sound h] at hf; cases hf
  · rcases ha with ha | ha
    · exact ha hx
    · simp only [anchorLastB, hb, hv] at ha; cases ha
  · rcases ht with ht | ht
    · exact ht hx
    · simp only [tagLastB, hb, hv] at ht; cases ht
end P287

namespace P287
def AheadObl (input : String) (sc : ScannerState) (b : Bool) (s' : ScannerState) : Prop :=
  (∀ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) → ContentStep s_prep s' c →
      c = '&' ∨ c = '!' → KeyOwed ⟨input.toList, 0⟩ sc s_prep s' c ∧ (b = true → PropRunOwed sc s_prep c)) →
    PropAheadFree ⟨input.toList, 0⟩ s'
end P287

namespace P287
def stepOkB (s : ScannerState) : Option ScannerState :=
  match scanNextToken_preprocess s with
  | .ok (some (_, c)) =>
    let p := P205.prepS s
    if contentArmB s c then
      let t := P214.contS p c
      if contentClearB s p c && keyOkB s p t c && t.flowLevel == 0 then some t else none
    else if c == ':' && indicatorArmB s ':' then
      let t := P222.indS p ':'
      if colonClearB s p && (t.simpleKeyAllowed || !keyColonB t) && t.flowLevel == 0
      then some t else none
    else if (c == '-' || c == '?') && indicatorArmB s c then
      let t := P222.indS p c
      if owedClearB s p c && (t.simpleKeyAllowed || !keyColonB t) && t.flowLevel == 0 then some t else none
    else if markerArmB s c then
      let t := markS p
      if (t.simpleKeyAllowed || !keyColonB t) && t.flowLevel == 0 then some t else none
    else if directiveArmB s c then
      match scanDirective p with
      | .ok t =>
        if (t.col != 0 || t.simpleKeyAllowed) && (t.simpleKeyAllowed || !keyColonB t) && t.flowLevel == 0
        then some t else none
      | _ => none
    else none
  | _ => none
end P287

namespace P287
lemma step_sound {input : String} {s t s' : ScannerState} (h : stepOkB s = some t)
    (h_ok : scanNextToken s = .ok (some s')) : s' = t ∧ s'.flowLevel = 0 ∧ BlockObl input s s' := by
  have key : ∀ {u : ScannerState}, (u.simpleKeyAllowed || !keyColonB u) = true →
      u.simpleKeyAllowed = false → PropColonKey ⟨input.toList, 0⟩ u := fun {u} hk ha => by
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hk
    rcases hk with hk | hk
    · rw [hk] at ha; cases ha
    · exact .inr (colonKey_of_noColon hk)
  unfold stepOkB at h
  split at h
  · rename_i p0 c hp0
    dsimp only at h
    split at h
    · rename_i harm
      obtain ⟨hp, hc, rfl⟩ := contentStep_of harm h_ok
      split at h
      · rename_i hok
        simp only [Bool.and_eq_true, beq_iff_eq] at hok
        obtain ⟨⟨hcl, hk⟩, hfl⟩ := hok
        have harm' := harm
        simp only [contentArmB, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at harm'
        refine ⟨Option.some.inj h, hfl, refute_content hp (gate_structural harm'.1.1.1.1.2)
          (by have := okN_eq harm'.1.1.1.2; unfold P146.ad at this; exact this) (contentClear_sound hp hcl),
          fun hkk ha => ?_⟩
        simp only [keyOkB, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hk
        obtain ⟨hO, hPO⟩ := hkk _ _ hp hc
        rcases hk with ((hk | hk) | hk) | ⟨hpl, hk⟩
        · rw [hk] at ha; cases ha
        · exact .inr (colonKey_of_noColon hk)
        · rcases hk with (hk | hk) | hk
          · exact absurd hO (P278.clear_sound hp hk)
          · exact absurd hO (P285.compactClear_sound hp hk)
          · simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hk
            obtain ⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩ := hk
            refine absurd hO (SavedBody.not_keyOwed ⟨k1, k2, k3, k6, ?_⟩ k4 k5)
            rcases k7 with (k7 | k7) | k7
            · exact .inl k7
            · exact .inr (.inl k7)
            · split at k7
              · rename_i top hb
                simp only [Bool.and_eq_true, beq_iff_eq] at k7
                exact .inr (.inr ⟨top, hb, k7.1, k7.2⟩)
              · cases k7
        · exact absurd (hPO (P278.prop_iff.mpr hpl)) (P281.propClear_sound hk)
      · cases h
    · split at h
      · rename_i hcol
        simp only [Bool.and_eq_true, beq_iff_eq] at hcol
        obtain ⟨rfl, harm⟩ := hcol
        obtain ⟨hp, hi, rfl⟩ := indicatorStep_of harm h_ok
        split at h
        · rename_i hok
          simp only [Bool.and_eq_true, beq_iff_eq] at hok
          obtain ⟨⟨hcl, hk⟩, hfl⟩ := hok
          have harm' := harm
          simp only [indicatorArmB, Bool.and_eq_true, Bool.not_eq_true'] at harm'
          exact ⟨Option.some.inj h, hfl, refute_indicator hp (gate_structural harm'.1.1.2) hi
            (fun hc => by rcases hc with hc | hc <;> cases hc) (fun _ => colonClear_sound hp hcl),
            fun _ ha => key hk ha⟩
        · cases h
      · split at h
        · rename_i hcol
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcol
          obtain ⟨hc, harm⟩ := hcol
          obtain ⟨hp, hi, rfl⟩ := indicatorStep_of harm h_ok
          split at h
          · rename_i hok
            simp only [Bool.and_eq_true, beq_iff_eq] at hok
            obtain ⟨⟨hcl, hk⟩, hfl⟩ := hok
            have harm' := harm
            simp only [indicatorArmB, Bool.and_eq_true, Bool.not_eq_true'] at harm'
            exact ⟨Option.some.inj h, hfl, refute_indicator hp (gate_structural harm'.1.1.2) hi
              (fun _ => owedClear_sound hp hcl) (fun hc' => by rcases hc with hc | hc <;> rw [hc] at hc' <;> cases hc'),
              fun _ ha => key hk ha⟩
          · cases h
        · split at h
          · rename_i harm
            obtain ⟨hp, hm, rfl⟩ := markerStep_of harm h_ok
            split at h
            · rename_i hok
              simp only [Bool.and_eq_true, beq_iff_eq] at hok
              obtain ⟨hk, hfl⟩ := hok
              have harm' := harm
              simp only [markerArmB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at harm'
              exact ⟨Option.some.inj h, hfl, refute_marker hp harm'.1.2 hm, fun _ ha => key hk ha⟩
            · cases h
          · split at h
            · rename_i harm
              obtain ⟨hp, hcol, hd⟩ := directiveStep_of harm h_ok
              rw [hd] at h
              dsimp only at h
              split at h
              · rename_i hok
                simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hok
                obtain ⟨⟨hls, hk⟩, hfl⟩ := hok
                have harm' := harm
                simp only [directiveArmB, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at harm'
                refine ⟨Option.some.inj h, hfl, refute_directive hp hcol ⟨harm'.1.2, harm'.2⟩ hd ?_,
                  fun _ ha => key ((Bool.or_eq_true _ _).mpr hk) ha⟩
                rintro ⟨h1, h2⟩
                rcases hls with hls | hls
                · exact absurd h1 hls
                · rw [hls] at h2; cases h2
              · cases h
            · cases h
  · cases h
end P287

namespace P287
def flowOpenClearB (s p : ScannerState) : Bool :=
  !P166.residueB s && (s.offset == 0 || !P269.finLastB s) &&
    (((s.col != 0 || decide (s.currentIndent < 0)) && p.peek? != some '#') || P278.noTabB p) &&
    decide (L4YAML.Proofs.PreprocessIndentStable.minContentIndentOf s ≤ p.col)
end P287

namespace P287
def ksClearB (s : ScannerState) : Bool :=
  let p := P205.prepS s
  -- item 775: at a mapping level's column the open owes the later entry's residue alone;
  -- so under the sequence at its key's column (`SeqTop`)
  if P278.topB p || P278.seqTopB p then
    !s.directivesPresent && P278.noTabB p && (s.col == 0 || p.col + s.offset != s.col + p.offset)
  else
  -- item 857: the key's white run reads the tab still
  flowOpenClearB s p && P278.noTabB p && (s.col != 0 || s.allowDirectives) &&
    (s.col == 0 || p.col + s.offset != s.col + p.offset ||
      -- item 749: the compact key's line behind a `-` / `?` (`CompactGuard` refuted)
      (!s.allowDirectives && P165.entryLastB s && decide (p.line ≤ s.line) && P285.noRunTabB s p &&
        !P278.topB p)) &&
    decide (p.currentIndent < (p.col : Int))
end P287

namespace P287
def OpenObl (input : String) (sc : ScannerState) : Prop :=
  ¬ OpenResidue sc ∧ ¬ OpenFinished ⟨input.toList, 0⟩ sc ∧
    (∀ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) →
      ¬ OpenUnderRun ⟨input.toList, 0⟩ sc s_prep c)
end P287

namespace P287
def slotOpenB (p t : ScannerState) : Bool :=
  p.indents.any (fun e => e.column == (t.tokens[p.tokens.size]!.pos.col : Int)) &&
    (propsRunStart p.tokens p.tokens.size == p.tokens.size ||
      match prevRealIdx? p.tokens (propsRunStart p.tokens p.tokens.size) with
      | some j => p.tokens[j]!.val.offersNodeSlot
      | none => false)
end P287

namespace P287
def propOpenB (p : ScannerState) : Bool :=
  (match prevRealIdx? p.tokens p.tokens.size with
    | some k => p.tokens[k]!.val.isNodeProperty
    | none => false) && !p.simpleKeyAllowed && (danglingNodePos? p).isSome
end P287

namespace P287
lemma slotOpen_sound {p t : ScannerState} (h : (slotOpenB p t || propOpenB p) = true) : SlotOpen p t := by
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · simp only [slotOpenB, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    refine .inl ⟨h.1, h.2.imp id fun h2 => ?_⟩
    split at h2
    · rename_i j hj; exact ⟨j, hj, h2⟩
    · cases h2
  · simp only [propOpenB, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine .inr ⟨?_, h.1.2, fun hn => by rw [hn] at h; exact absurd h.2 (by decide)⟩
    have h1 := h.1.1
    split at h1
    · rename_i k hk; exact ⟨k, hk, h1⟩
    · cases h1
end P287

namespace P287
def OpenObl' (input : String) (sc s' : ScannerState) : Prop :=
  ¬ OpenResidue sc ∧ ¬ OpenOwed ⟨input.toList, 0⟩ sc s'
end P287

namespace P287
lemma flowOpenClear_sound {input : String} {s p : ScannerState} {c : Char}
    (hp : scanNextToken_preprocess s = .ok (some (p, c)))
    (h : flowOpenClearB s p = true) : OpenObl input s := by
  simp only [flowOpenClearB, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
    Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨⟨hr, hf⟩, ht⟩, hm⟩ := h
  have h_in := L4YAML.Proofs.TabIndentBridge.preprocess_input hp
  refine ⟨P166.residue_false hr, fun ⟨_, _, _, _, _, h_off, h_last⟩ => ?_, fun p' c' hp' hu => ?_⟩
  · rcases hf with hf | hf
    · omega
    · exact P269.not_finishedLast_of hf h_last
  · rw [hp] at hp'
    obtain ⟨rfl, rfl⟩ : p = p' ∧ c = c' := by simpa using hp'
    rcases ht with ⟨hc0, hpk⟩ | ht
    · have := hu.col hp (fun e => hpk (by rw [L4YAML.Proofs.StreamAccum.preprocess_some_peek hp, e])) (hc0.imp (fun h => by omega) id)
      omega
    rcases hu.landing h_in with hu | hu
    · omega
    · exact P278.noTab_sound ht hu
end P287

namespace P287
lemma ksClear_sound {input : String} {s p : ScannerState} {c : Char}
    (hp : scanNextToken_preprocess s = .ok (some (p, c))) (hc : c = '[' ∨ c = '{')
    (h : ksClearB s = true) :
    ¬ (s.directivesPresent = true ∨ KeyOpenResidue ⟨input.toList, 0⟩ s p) := by
  have he := P205.prepS_eq hp
  have h_in := L4YAML.Proofs.TabIndentBridge.preprocess_input hp
  have h_pk := L4YAML.Proofs.StreamAccum.preprocess_some_peek hp
  simp only [ksClearB, ← he] at h
  split at h
  · rename_i htop
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq,
      Bool.not_eq_true'] at h
    obtain ⟨⟨hd', ht⟩, hoff⟩ := h
    have h_top : (∃ ks, levelsOf p = FrameLevel.map p.col :: ks) ∨ SeqTop p := by
      rcases Bool.or_eq_true_iff.mp htop with htop | htop
      · exact .inl (P278.top_of htop)
      · exact .inr (P278.seqTop_iff.mpr htop)
    rintro (hd | ⟨-, hw⟩ | ⟨hnt, hns, -⟩)
    · rw [hd'] at hd; cases hd
    · exact P278.noTab_sound ht (hw.tab hoff h_in)
    · exact h_top.elim hnt hns
  rename_i htop
  obtain ⟨htop, hsq⟩ : P278.topB p = false ∧ P278.seqTopB p = false := by simpa using htop
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨ho, ht⟩, hl⟩, hs⟩, hright⟩ := h
  obtain ⟨h_res, h_of, -⟩ := flowOpenClear_sound (input := input) hp ho
  rintro (hd | ⟨⟨h_top | h_sq, -⟩ | ⟨-, -, (hk | ⟨_, h_corr, hz, h_nd⟩ | ⟨hw, hcg⟩ | ⟨hpr, -⟩) | hle⟩⟩)
  · exact h_res (.inl hd)
  · exact P285.not_top_of htop h_top
  · rw [P278.seqTop_iff.mp h_sq] at hsq; cases hsq
  · exact h_of hk
  · rcases hl with hl | hl
    · exact hl (by rw [← h_corr.col_eq]; exact hz)
    · rw [hl] at h_nd; cases h_nd
  · rcases hs with (h3 | h3) | h3
    · rcases hw.offsets h_in with ⟨h1, h2⟩ | -
      · exact h1 h3
      · exact P278.noTab_sound ht (hw.tab (.inl h3) h_in)
    · rcases hw.offsets h_in with ⟨h1, h2⟩ | -
      · exact h3 h2
      · exact P278.noTab_sound ht (hw.tab (.inr h3) h_in)
    · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h3
      obtain ⟨⟨⟨⟨hd, he⟩, hln⟩, hrt⟩, htop⟩ := h3
      rcases hcg hd (P165.entryLast_iff_B.mpr he) (P285.not_top_of htop) with h | h
      · omega
      · exact P285.noRunTab_sound hrt h
  · rw [h_pk] at hpr
    rcases hc with rfl | rfl <;> simp at hpr
  · omega
end P287

namespace P287
def propOpenClearB (s : ScannerState) : Bool :=
  let p := P205.prepS s
  decide (p.line ≤ s.line) && s.col != 0 && p.offset != s.offset && s.simpleKey.pos.line == p.line
end P287

namespace P287
lemma propOpenClear_sound {s p : ScannerState} {c : Char}
    (hp : scanNextToken_preprocess s = .ok (some (p, c))) (h : propOpenClearB s = true) :
    ¬ PropOpenOwed s p := by
  have he := P205.prepS_eq hp
  simp only [propOpenClearB, ← he, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  rintro (h | h | h | h)
  · omega
  · exact h2 h
  · exact h3 h
  · exact h h4
end P287

namespace P287
def nextFlag (s : ScannerState) (b : Bool) (s' : ScannerState) : Bool :=
  if s.flowLevel == 0 then
    if decide (1 ≤ s'.flowLevel) then !(ksClearB s || (!s.directivesPresent && b && propOpenClearB s))
    else propStepClearB s || (b && propRunClearB s)
  else b && s'.flowLevel != 0
end P287

namespace P287
def stepB (s : ScannerState) (b : Bool) : Option ScannerState :=
  if s.flowLevel == 0 then
    match stepOkB s with
    | some t => if aheadB t || propStepClearB s || (b && propRunClearB s) then some t else none
    | none =>
      match scanNextToken_preprocess s, scanNextToken s with
      | .ok (some (p, c)), .ok (some t) =>
        if decide (1 ≤ t.flowLevel) && (c == '[' || c == '{') &&
            (flowOpenClearB s p || (!P166.residueB s && (slotOpenB p t || propOpenB p))) then some t else none
      | _, _ => none
  else
    match scanNextToken s with
    | .ok (some t) =>
      if (t.flowLevel == 0 && ((t.col == 0 && !t.simpleKeyAllowed) || (b && !t.simpleKeyAllowed && keyColonB t) ||
        !aheadB t))
      then none else some t
    | _ => none
end P287

namespace P287
def StepObl (input : String) (s : ScannerState) (b : Bool) (s' : ScannerState) : Prop :=
  (s.flowLevel = 0 → s'.flowLevel = 0 → BlockObl input s s' ∧ AheadObl input s b s') ∧
  (s.flowLevel = 0 → 1 ≤ s'.flowLevel → OpenObl' input s s' ∧
    ∀ p c, scanNextToken_preprocess s = .ok (some (p, c)) → c = '[' ∨ c = '{') ∧
  (1 ≤ s.flowLevel → s'.flowLevel = 0 → ¬ (s'.col = 0 ∧ s'.simpleKeyAllowed = false) ∧
    (b = true → PropColonKey ⟨input.toList, 0⟩ s') ∧ PropAheadFree ⟨input.toList, 0⟩ s')
end P287

namespace P287
lemma stepB_sound {input : String} {s t s' : ScannerState} {b : Bool} (h : stepB s b = some t)
    (h_ok : scanNextToken s = .ok (some s')) : s' = t ∧ StepObl input s b s' := by
  unfold stepB at h
  split at h
  · rename_i h0
    have h0 : s.flowLevel = 0 := by simpa using h0
    split at h
    · rename_i t' hs
      obtain ⟨rfl, hfl, hb⟩ := step_sound (input := input) hs h_ok
      split at h
      · rename_i hah
        obtain rfl := Option.some.inj h
        refine ⟨rfl, fun _ _ => ⟨hb, fun hk => ?_⟩, fun _ h1 => by omega, fun h1 _ => by omega⟩
        simp only [Bool.or_eq_true] at hah
        rcases hah with (hah | hah) | hah
        · exact ahead_sound hah
        · unfold propStepClearB at hah
          split at hah
          · rename_i p0 c hp0
            simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hah
            obtain ⟨⟨hc, harm⟩, hcl⟩ := hah
            obtain ⟨hp, hcs, rfl⟩ := contentStep_of harm h_ok
            have hO := (hk _ _ hp hcs hc).1
            rcases hcl with hcl | hcl
            · exact absurd hO (P278.clear_sound hp hcl)
            · exact absurd hO (P285.compactClear_sound hp hcl)
          · cases hah
        · simp only [Bool.and_eq_true] at hah
          obtain ⟨hbt, hrun⟩ := hah
          have hrun' := hrun
          unfold propRunClearB at hrun'
          split at hrun'
          · rename_i p0 c hp0
            simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hrun'
            obtain ⟨hc, harm⟩ := hrun'.1.1.1.1.1.1
            obtain ⟨hp, hcs, rfl⟩ := contentStep_of harm h_ok
            exact absurd ((hk _ _ hp hcs hc).2 hbt) (propRunClear_sound hp hrun)
          · cases hrun'
      · cases h
    · split at h
      · rename_i p c t' hp ht
        rw [h_ok] at ht
        obtain rfl : s' = t' := by simpa using ht
        split at h
        · rename_i hok
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
          obtain ⟨⟨h1, hc⟩, hcl⟩ := hok
          refine ⟨Option.some.inj h, fun _ h0' => by omega,
            fun _ _ => ⟨?_, fun p' c' hp' => ?_⟩, fun h1' _ => by omega⟩
          · rcases hcl with hcl | hcl
            · obtain ⟨hr, hf, hu⟩ := flowOpenClear_sound (input := input) hp hcl
              exact ⟨hr, fun ho => ho.1.elim hf fun ⟨p', c', hp', h⟩ => hu p' c' hp' h⟩
            · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcl
              exact ⟨P166.residue_false hcl.1, fun ho => ho.2 p c hp (slotOpen_sound ((Bool.or_eq_true _ _).mpr hcl.2))⟩
          rw [hp] at hp'
          obtain ⟨-, rfl⟩ : p = p' ∧ c = c' := by simpa using hp'
          exact hc
        · cases h
      · cases h
  · rename_i h0
    have h0 : s.flowLevel ≠ 0 := by simpa using h0
    split at h
    · rename_i t' ht
      rw [h_ok] at ht
      obtain rfl : s' = t' := by simpa using ht
      split at h
      · cases h
      · rename_i hcl
        refine ⟨Option.some.inj h, fun h => absurd h h0, fun h => absurd h h0,
          fun _ hz => ⟨fun ⟨hcol, hka⟩ => hcl (by simp [hz, hcol, hka]), fun hb => ?_, ?_⟩⟩
        rotate_left
        · apply ahead_sound
          cases hah : aheadB s' with
          | true => rfl
          | false => exact (hcl (by simp [hz, hah])).elim
        by_cases ha : s'.simpleKeyAllowed = true
        · exact .inr (colonKey_of_allowed hz ha)
        · have ha : s'.simpleKeyAllowed = false := by simpa using ha
          refine .inr (colonKey_of_noColon ?_)
          cases hk : keyColonB s' with
          | false => rfl
          | true => exact (hcl (by simp [hz, hb, ha, hk])).elim
    · cases h
end P287

namespace P287
def walk : Nat → ScannerState → Bool → Bool
  | 0, _, _ => false
  | n + 1, s, b => okN (scanNextToken s) ||
      (match stepB s b with | some t => walk n t (nextFlag s b t) | none => false)
end P287

namespace P287
lemma walk_step {input : String} {n : Nat} {s s' : ScannerState} {b : Bool} (h : walk n s b = true)
    (h_ok : scanNextToken s = .ok (some s')) :
    (∃ m, walk m s' (nextFlag s b s') = true) ∧ StepObl input s b s' := by
  cases n with
  | zero => simp [walk] at h
  | succ n =>
    simp only [walk, Bool.or_eq_true] at h
    rcases h with h | h
    · rw [okN_eq h] at h_ok; cases h_ok
    · cases hs : stepB s b with
      | none => rw [hs] at h; cases h
      | some t =>
        rw [hs] at h
        obtain ⟨rfl, hb⟩ := stepB_sound (input := input) hs h_ok
        exact ⟨⟨n, h⟩, hb⟩
end P287

namespace P287
inductive FlagPath (input : String) : ScannerState → Bool → Prop where
  | seed : FlagPath input (scanSeed input) false
  | step {s t b} : FlagPath input s b → scanNextToken s = .ok (some t) → FlagPath input t (nextFlag s b t)
end P287

namespace P287
lemma flagPath_of_prefix {input : String} {sc : ScannerState} (path : ScanPrefix input sc) :
    ∃ b, FlagPath input sc b := by
  induction path with
  | seed => exact ⟨_, .seed⟩
  | step _ h_ok ih => obtain ⟨b, hb⟩ := ih; exact ⟨_, hb.step h_ok⟩
end P287

namespace P287
lemma walk_reach {input : String} {n : Nat} (h : walk n (scanSeed input) false = true) {sc : ScannerState}
    {b : Bool} (path : FlagPath input sc b) : ∃ m, walk m sc b = true := by
  induction path with
  | seed => exact ⟨n, h⟩
  | step _ h_ok ih => obtain ⟨m, hm⟩ := ih; exact (walk_step (input := input) hm h_ok).1
end P287

namespace P287
lemma prefix_of_flagPath {input : String} {sc : ScannerState} {b : Bool} (fp : FlagPath input sc b) :
    ScanPrefix input sc := by
  induction fp with
  | seed => exact .seed
  | step _ h_ok ih => exact ih.step h_ok
end P287

namespace P287
lemma propStepClear_of_flag {input : String} {sc : ScannerState} {b : Bool} (fp : FlagPath input sc b)
    (hb : b = true) (h0 : sc.flowLevel = 0) : PropStepClear input sc := by
  induction fp with
  | seed => cases hb
  | @step s t b0 fp0 h_ok ih =>
    unfold nextFlag at hb
    by_cases hs : s.flowLevel = 0
    · have hd : decide (1 ≤ t.flowLevel) = false := by simp [h0]
      simp only [hs, beq_self_eq_true, if_true, hd, Bool.false_eq_true, if_false, Bool.or_eq_true,
        Bool.and_eq_true] at hb
      rcases hb with hb | ⟨hb0, hrun⟩
      · unfold propStepClearB at hb
        split at hb
        · rename_i p0 c hp0
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hb
          obtain ⟨⟨hc, harm⟩, hcl⟩ := hb
          obtain ⟨hp, hcs, rfl⟩ := contentStep_of harm h_ok
          exact .first (prefix_of_flagPath fp0) h_ok hs hp hcs hc
            (hcl.elim (P278.clear_sound hp) (P285.compactClear_sound hp))
        · cases hb
      · have hrun' := hrun
        unfold propRunClearB at hrun'
        split at hrun'
        · rename_i p0 c hp0
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hrun'
          obtain ⟨hc, harm⟩ := hrun'.1.1.1.1.1.1
          obtain ⟨hp, hcs, rfl⟩ := contentStep_of harm h_ok
          exact .more (ih hb0 hs) (prefix_of_flagPath fp0) h_ok hs hp hcs hc (propRunClear_sound hp hrun)
        · cases hrun'
    · have : (s.flowLevel == 0) = false := by simpa using hs
      simp [this, h0] at hb
end P287

namespace P287
lemma flag_of_keyOpen {input : String} {n : Nat} (h : walk n (scanSeed input) false = true) {sc : ScannerState}
    (hk : KeyOpenPath input sc) : FlagPath input sc true := by
  induction hk with
  | @opened sc s' s_prep c path h_ok h0 h1 hp hres =>
    obtain ⟨b, fp⟩ := flagPath_of_prefix path
    obtain ⟨m, hm⟩ := walk_reach h fp
    obtain ⟨-, hc⟩ := (walk_step (input := input) hm h_ok).2.2.1 h0 h1
    have hfl : nextFlag sc b s' = true := by
      have h1' : decide (1 ≤ s'.flowLevel) = true := by simpa using h1
      cases hk : ksClearB sc with
      | true => exact (ksClear_sound hp (hc _ _ hp) hk (hres.imp_right And.left)).elim
      | false =>
        cases hq : (!sc.directivesPresent && b && propOpenClearB sc) with
        | false => simp [nextFlag, h0, hk, hq, h1']
        | true =>
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hq
          obtain ⟨⟨hd, hb⟩, hpc⟩ := hq
          rcases hres with hd' | ⟨-, hpo⟩
          · rw [hd] at hd'; cases hd'
          · exact absurd (hpo (propStepClear_of_flag fp hb h0)) (propOpenClear_sound hp hpc)
    simpa [hfl] using fp.step h_ok
  | @step sc s' _ h_ok h1 h1' ih =>
    have hfl : nextFlag sc true s' = true := by
      have : (sc.flowLevel == 0) = false := by simp; omega
      simp [nextFlag, this]; omega
    simpa [hfl] using ih.step h_ok
end P287

namespace P287
lemma sides_of_walk {input : String} {n : Nat} (h : walk n (scanSeed input) false = true) :
    TraceSides input := by
  have blk : ∀ {sc s' : ScannerState}, BaseStep input sc s' → s'.flowLevel = 0 →
      BlockObl input sc s' ∧ ((∀ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) →
        ContentStep s_prep s' c → c = '&' ∨ c = '!' → KeyOwed ⟨input.toList, 0⟩ sc s_prep s' c ∧
          (PropStepClear input sc → PropRunOwed sc s_prep c)) → PropAheadFree ⟨input.toList, 0⟩ s') :=
    fun {sc s'} B h0' => by
    obtain ⟨b, fp⟩ := flagPath_of_prefix B.2.2.1
    obtain ⟨m, hm⟩ := walk_reach h fp
    obtain ⟨hbo, hao⟩ := (walk_step hm B.1).2.1 B.2.1 h0'
    exact ⟨hbo, fun hk => hao fun p c hp hcs hc =>
      ⟨(hk p c hp hcs hc).1, fun hb => (hk p c hp hcs hc).2 (propStepClear_of_flag fp hb B.2.1)⟩⟩
  have cls : ∀ {sc s' : ScannerState}, CloseStep input sc s' → ∀ b, FlagPath input sc b →
      ¬ (s'.col = 0 ∧ s'.simpleKeyAllowed = false) ∧
        (b = true → PropColonKey ⟨input.toList, 0⟩ s') ∧ PropAheadFree ⟨input.toList, 0⟩ s' :=
    fun {sc s'} C b fp => by
      obtain ⟨m, hm⟩ := walk_reach h fp
      exact (walk_step (input := input) hm C.1).2.2.2 C.2.1 C.2.2.1
  have opn : ∀ {sc s' : ScannerState}, BaseStep input sc s' → 1 ≤ s'.flowLevel →
      ¬ OpenOwed ⟨input.toList, 0⟩ sc s' := fun {sc s'} B h1 => by
    obtain ⟨b, fp⟩ := flagPath_of_prefix B.2.2.1
    obtain ⟨m, hm⟩ := walk_reach h fp
    exact ((walk_step (input := input) hm B.1).2.2.1 B.2.1 h1).1.2
  refine ⟨fun sc s' p B h0' => (blk B h0').1.1.1 p, fun sc s' p c B h0' hp hg hn hcs _ => (blk B h0').1.1.2.1 p c hp hg hn hcs,
    fun sc s' p c B h0' hp hg hn hcs _ => (blk B h0').1.1.2.1 p c hp hg hn hcs,
    fun sc s' p c B h0' hp hg hin hc _ => (blk B h0').1.1.2.2.1 p c hp hg hin hc,
    fun sc s' p c B h0' hp hg hin hc _ => (blk B h0').1.1.2.2.1 p c hp hg hin hc, fun sc s' p B h0' hp hg hin _ _ => (blk B h0').1.1.2.2.2 p hp hg hin,
    fun sc s' p B h0' hp hg hin h => (blk B h0').1.1.2.2.2 p hp hg hin h.owed,
    fun sc s' p B h0' hp hg hin h => (blk B h0').1.1.2.2.2 p hp hg hin h.owed,
    fun sc s' p B h0' hp hg hin h => (blk B h0').1.1.2.2.2 p hp hg hin h.owed,
    fun sc s' p B h0' hp hg hin h => (blk B h0').1.1.2.2.2 p hp hg hin h.owed,
    fun sc s' p B h0' hp hg hin _ h => (blk B h0').1.1.2.2.2 p hp hg hin h.owed,
    fun sc s' p c B h0' hp hcs ha hko hpo _ => (blk B h0').1.2 (fun p' c' hp' _ => ?_) ha,
    fun sc s' B h0' hn ha => (blk B h0').1.2 (fun p c hp hcs => absurd hcs (hn p c hp)) ha,
    fun sc s' B h0' _ => sideAheadValue input sc s' B h0' ‹_›, fun sc s' B h0' _ => sideAheadSeq input sc s' B h0' ‹_›,
    fun sc s' B h0' _ _ => (blk B h0').2, fun sc s' B h1 _ => opn B h1, fun sc s' B h1 _ => opn B h1, fun sc s' B h1 _ _ => opn B h1, fun sc s' B h1 _ _ => opn B h1,
    fun sc s' C => ?_,
    fun sc s' C hk => (cls C true (flag_of_keyOpen h hk.path)).2.1 rfl,
    fun sc s' C hk => sideCloseKeySeq input sc s' C hk,
    fun sc s' C hk => (cls C true (flag_of_keyOpen h hk.path)).2.1 rfl, fun sc s' C => ?_⟩
  · obtain ⟨rfl, rfl⟩ := pre_inj hp hp'
    exact ⟨hko, hpo⟩
  · obtain ⟨b, fp⟩ := flagPath_of_prefix C.2.2.2.1
    exact (cls C b fp).1
  · obtain ⟨b, fp⟩ := flagPath_of_prefix C.2.2.2.1
    exact (cls C b fp).2.2
end P287

namespace P287
lemma gap_of_walk {input : String} {n : Nat} (h : walk n (scanSeed input) false = true) :
    FramesColonGap (ScanPrefix input) (KeyOpenPath input) input :=
  framesColonGap_of_sides (sides_of_walk h)
end P287

namespace P287
lemma trace_of_walk {input : String} {n : Nat} (h : walk n (scanSeed input) false = true)
    (tokens : Array (Positioned YamlToken)) (hs : scan input = .ok tokens) :
    TraceOf input (L4YAML.Proofs.Serialization.TokenEvents.tokenEvents tokens) :=
  scan_trace_of_gap input tokens (gap_of_walk h).framesKeyGap.framesFlowGap.framesGap.gap hs
end P287

namespace P287
def stopOf (s : ScannerState) : String :=
  match scanNextToken_preprocess s with
  | .ok (some (_, c)) =>
    let p := P205.prepS s
    if contentArmB s c then
      let t := P214.contS p c
      if !contentClearB s p c then
        (if !(s.offset == 0 || !P269.finLastB s) then "content: behind a finished node"
          else if c == '&' || c == '!' || c == '*' then "content: property or alias"
          else if !decide (p.currentIndent < (p.col : Int)) then "content: at or left of the top level"
          else "content: under the floor or behind a tab")
      else if !keyOkB s p t c then "content: the key's side"
      else if !(aheadB t || propStepClearB s) then "content: a property no key's state is behind" else "content: into flow"
    else if indicatorArmB s c then
      (if c == ':' then (if !colonClearB s p then
          (if (p.simpleKey.pos.offset == p.offset || !p.simpleKey.possible) && !(s.offset == 0 || !P269.finLastB s) then "colon: self-saved behind a finished node"
            else if (p.simpleKey.pos.offset == p.offset || !p.simpleKey.possible) && !(s.needIndentCheck || !nextIsSepB s || P269.nodeLastB s) then "colon: self-saved behind a separator"
            else if !decide (p.currentIndent < (p.col : Int)) then "colon: at or left of the top level"
            else if !decide (p.currentIndent < (p.simpleKey.pos.col : Int)) then "colon: key at the top level"
            else if !decide (p.offset < s.offset + p.col) then "colon: a line start behind the park"
            else "colon: other")
          else "colon: the key's side")
        else if decide (p.currentIndent < (p.col : Int)) then
          (if !(s.offset == 0 || !P269.finLastB s) then s!"indicator {c}: right of the top level behind a finished node"
            else if !(s.needIndentCheck || !nextIsSepB s || P269.nodeLastB s) then s!"indicator {c}: right of the top level on a `:` park's or a property's line"
            else s!"indicator {c}: right of the top level, other")
        else if !(match levelsOf p with | l :: _ => l == ({ width := p.col, isSeq := c == '-' } : FrameLevel) | [] => false) then
          s!"indicator {c}: no level of its kind at its column"
        else if !(s.needIndentCheck || !nextIsSepB s || P269.nodeLastB s) then s!"indicator {c}: at its level behind a separator"
        else s!"indicator {c}: at its level on the node's line")
    else if markerArmB s c then "marker: the key's side"
    else if c == '%' then "directive"
    else if s.flowLevel != 0 then "flow: the base close"
    else if !(c == '[' || c == '{') then "flow: other"
    else if P166.residueB s then "flow open: residue"
    else if !(s.offset == 0 || !P269.finLastB s) then "flow open: behind a finished node"
    else "flow open: under the floor or behind a tab"
  | _ => "refused"
end P287

namespace P287
def firstStop : Nat → ScannerState → Bool → String
  | 0, _, _ => "fuel"
  | n + 1, s, b => if okN (scanNextToken s) then "clear" else
      match stepB s b with | some t => firstStop n t (nextFlag s b t) | none => stopOf s
end P287

namespace P287
def clearB (r : String) : Bool := walk ((r.utf8ByteSize + 1) * 4) (scanSeed r) false
end P287

namespace P287
def stop (r : String) : String := firstStop ((r.utf8ByteSize + 1) * 4) (scanSeed r) false
end P287
-- Native fold certificate for the formerly stopped case.
lemma traceNestedEmptyKey (tokens : Array (Positioned YamlToken)) (h : scan "?\n :" = .ok tokens) :
    TraceOf "?\n :" (L4YAML.Proofs.Serialization.TokenEvents.tokenEvents tokens) :=
  P287.trace_of_walk (n := 16) (by native_decide) tokens h
#print axioms traceNestedEmptyKey
/-- The nine exact accepted inputs whose first-stop colon check failed before the refinement. -/
def nestedEmptyKeyCases : List String := ["?\n :", "? \n :", "?\n- :", "?\n : ", "?\n :\n", "?\n  :", "?\n\n :", "\n?\n :", "? a\n?\n :"]

lemma tracePreviouslyStopped (input : String) (h : input ∈ nestedEmptyKeyCases)
    (tokens : Array (Positioned YamlToken)) (hs : scan input = .ok tokens) :
    TraceOf input (L4YAML.Proofs.Serialization.TokenEvents.tokenEvents tokens) := by
  have hall : nestedEmptyKeyCases.all (fun i => P287.walk 64 (scanSeed i) false) = true := by native_decide
  have hw := List.all_eq_true.mp hall input h
  exact P287.trace_of_walk (n := 64) hw tokens hs
#print axioms tracePreviouslyStopped
end Tests.AdversarialInstantiation
