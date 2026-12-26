import GrammarEntryMeasure
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.SurfaceSpan L4YAML.Proofs.CouplingBridge
open L4YAML.Tests.Guards.GrammarBlockOwnerPlan
open L4YAML.Tests.Guards.GrammarBlockOwnerLicense (Warrant add)
open L4YAML.Tests.Guards.GrammarLicensedExecution L4YAML.Tests.Guards.GrammarLicensedDispatch
open L4YAML.Tests.Guards.GrammarLicensedKeyProgram L4YAML.Tests.Guards.GrammarLicensedKeyExec
open L4YAML.Tests.Guards.GrammarBlockKeySource L4YAML.Tests.Guards.GrammarBlockKeyOrigin
open L4YAML.Tests.Guards.GrammarFloorInterior L4YAML.Tests.Guards.GrammarDocumentWindow
open L4YAML.Tests.Guards.GrammarNativeSuccessAdvance L4YAML.Tests.Guards.GrammarDocumentEndCut
open L4YAML.Tests.Guards.GrammarAtomicBoundary
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.GrammarLicensedBodyCursor L4YAML.Tests.Guards.GrammarEntryMeasure
open L4YAML.Tests.Guards.GrammarBlockCustody (Segment)
open L4YAML.Proofs.PreprocessIndentStable
namespace L4YAML.Tests.Guards.GrammarRoute


/-- Every native prefix has an original producer, even if the next step fails. -/
inductive Outside (i : String) (s : ScannerState) : Prop where
  | done : (skipSep (surf i s)).chars=[] → Outside i s
  | directive {q r} : skipSep q=skipSep (surf i s) → SLDirective q r → s.allowDirectives=true → Outside i s
  | start {q r} : skipSep q=skipSep (surf i s) → SCDirectivesEnd q r → Outside i s
  | finish {q r} : skipSep q=skipSep (surf i s) → SCDocumentEnd q r → Outside i s
  | source {A B q r b e} : DocumentWindow i b e → InBody i s b → e.chars.length≤r.chars.length →
      AtBoundary i s A q → Productive A B q r → Outside i s

def Inside (i : String) (s : ScannerState) :=
  ∃ b e r, DocumentWindow i b e ∧ (skipSep (surf i s)).chars.length<b.chars.length ∧
    e.chars.length≤r.chars.length ∧ CollectionCut i s r

/-- Walk the actual finite segment toward a putative unclassified state. -/
structure Route (i : String) (s z : ScannerState) : Prop where
  path : ScanPrefix i s
  rest : Segment s z
  stop : ¬Inside i z
  bad : z.flowLevel=0 → Outside i z → False

lemma Route.next {i : String} {s z : ScannerState} (h : Route i s z) (hz : s.flowLevel=0) (ho : Outside i s) :
    ∃ t, scanNextToken s=.ok (some t) ∧ Route i t z := by
  obtain ⟨path,rest,stop,bad⟩ := h
  cases rest with
  | nil => exact (bad hz ho).elim
  | cons hs hr => exact ⟨_,hs,.step path hs,hr,stop,bad⟩

inductive Mode where
  | ready | entry | armed

def Needs (m : Mode) (i : String) (s : ScannerState) (q : SurfPos) := match m with
  | .ready => Ready i s q
  | .entry => Entry i s q
  | .armed => s.simpleKeyAllowed=true

def Arrive (i : String) (z : ScannerState) (b : SurfPos) (A : Warrant) (r : SurfPos) (m : Mode) :=
  ∃ u, Route i u z ∧ InBody i u b ∧ AtBoundary i u A r ∧ Needs m i u r

structure Run (A B : Warrant) (q r : SurfPos) (x y : Mode) : Prop where
  sub : r.chars <:+ q.chars
  go : ∀ {i s z b e}, Route i s z → DocumentWindow i b e → InBody i s b →
    AtBoundary i s A q → Needs x i s q → e.chars.length≤r.chars.length → Arrive i z b B r y

abbrev LocalPlan (A : Warrant) (q r : SurfPos) := Run A A q r .ready .ready

lemma join {A B C : Warrant} {q r f : SurfPos} {x y w : Mode}
    (h : Run A B q r x y) (h' : Run B C r f y w) : Run A C q f x w := by
  refine ⟨h'.sub.trans h.sub,?_⟩
  intro i s z b e route doc pos hb hm hend
  obtain ⟨_,rt,pt,ht,mt⟩ := h.go route doc pos hb hm (Nat.le_trans hend h'.sub.length_le)
  exact h'.go rt doc pt ht mt hend

lemma use_producer {A : Warrant} {o : Owner} {q r f : SurfPos} {x : Mode}
    (hp : Run A (add A o) q r x .armed) (hk : Run (add A o) (add A o) r f .armed .ready) :
    Run A A q f x .ready := by
  have h := join hp hk
  refine ⟨h.sub,?_⟩
  intro i s z b e route doc pos hb hm hend
  obtain ⟨_,rt,pt,ht,mt⟩ := h.go route doc pos hb hm hend
  exact ⟨_,rt,pt,ht.release (fun _ h => .inl h),mt⟩

lemma armed {A : Warrant} {q r : SurfPos} (h : LocalPlan A q r) : Run A A q r .armed .ready :=
  ⟨h.sub,fun route doc pos hb hm => h.go route doc pos hb (.inl hm)⟩

lemma enter {A : Warrant} {q r : SurfPos} (h : LocalPlan A q r) : Run A A q r .entry .ready :=
  by
    refine ⟨h.sub,?_⟩
    intro i s z b e rt doc pos hb hm
    change Entry i s q at hm
    exact h.go rt doc pos hb (hm.imp_right (fun hl => by omega))

lemma Run.nil {A : Warrant} {q : SurfPos} : LocalPlan A q q :=
  ⟨List.suffix_refl _,fun route _ pos hb hm _ => ⟨_,route,pos,hb,hm⟩⟩

lemma Run.trivia {A : Warrant} {q r : SurfPos} (hs : r.chars <:+ q.chars)
    (he : skipSep q=skipSep r) : LocalPlan A q r :=
  ⟨hs,fun route _ pos hb hm _ => ⟨_,route,pos,hb.trivia he,Ready.suffix hm hs⟩⟩

lemma lineIndent {A : Warrant} {n : Nat} {q r : SurfPos} (hi : SIndent n q r)
    (hl : AtLine q) : Run A A q r .ready .entry := by
  refine ⟨sIndent_suffix hi,?_⟩
  intro i s z b e route doc pos hb hm hend
  by_cases hn : r.chars=[]
  · obtain ⟨_,hs,_⟩ := route.next hb.depth (.done (by rw [←hb.aligned,sindent_skip hi]; simp [skipSep,skip,hn]))
    exact (exhausted_no_success route.path (by rw [←hb.aligned,sindent_skip hi]; simp [skipSep,skip,hn]) hs).elim
  exact ⟨_,route,pos,hb.trivia (sindent_skip hi),line_entry hm hl hi hn⟩

lemma compactIndent {A : Warrant} {n : Nat} {q r : SurfPos} (hi : SIndent n q r) :
    Run A A q r .armed .entry :=
  ⟨sIndent_suffix hi,fun route _ pos hb hm _ => ⟨_,route,pos,hb.trivia (sindent_skip hi),.inl hm⟩⟩

inductive PairCut (i : String) (s : ScannerState) (A : Warrant) (key colon : SurfPos) : Prop where
  | keyAt {q} : AtBoundary i s A q → KeyMode s key q → LineSpan key q → KeyProgram q colon → PairCut i s A key colon
  | flowAt {r} : CollectionCut i s r → NativeEnv i s A → Parked s 0 key → LineSpan key r →
      KeyProgram r colon → PairCut i s A key colon

theorem step_pair {i : String} {s t : ScannerState} {b e : SurfPos} {A : Warrant}
    {key q colon after : SurfPos} {ev : List Event}
    (path : ScanPrefix i s) (hdoc : DocumentWindow i b e) (hpos : InBody i s b)
    (hk : TImplicitKey key colon ev) (hc : colonAt colon=true) (hl : GLit ':' colon after)
    (hb : AtBoundary i s A q) (hm : KeyMode s key q) (hline : LineSpan key q)
    (hprog : KeyProgram q colon) (htaille : e.chars.length≤after.chars.length)
    (hs : scanNextToken s=.ok (some t)) : (AtBoundary i t (add A (.implicitValue key colon)) after ∧ t.simpleKeyAllowed=true) ∨ PairCut i t A key colon := by
  have hkey := key_start_stop hk
  have hcolstop := skipSep_stop (lit_sepStop hl (by decide))
  have hclen := (glit_suffix hl).length_le
  rcases key_next hprog hb hline with ⟨hbc,hlin⟩|⟨a,r,hba,hlin,hprod,hrest⟩
  · have hmode := mode_trivia hm (boundary_same_skip hb hbc) hkey hcolstop
    obtain ⟨p,hp,hcorr,hd⟩ := actual_colon_receipt path hbc hl hc hs
    have hact := mode_prepare hmode hbc.depth hp hcorr hlin
    exact .inl ⟨run_original_implicit_colon path hbc hp hs hcorr hl hd hact hk,scanValue_simpleKeyAllowed hd⟩
  · have haStop := skipSep_stop (productive_sepStop (KeyProductive.source (A:=A) hprod))
    have hmode := mode_trivia hm (boundary_same_skip hb hba) hkey haStop
    have hrl := Nat.le_trans (Nat.le_trans htaille hclen) (key_suffix hrest).length_le
    cases hprod with
    | ordinary ho hsp =>
      rcases ordinary_cases ho with ho|ho
      · obtain ⟨ha,hh⟩ := run_key_simple path hba hmode hlin hsp ho hs
        exact .inr (.keyAt ha (.held hh) (hlin.trans hsp) hrest)
      · obtain ⟨hcut,henv,hpark⟩ := enter_key_collection path hba hmode hlin ho hs
        exact .inr (.flowAt hcut henv hpark (hlin.trans hsp) hrest)
    | plain hg hf =>
      obtain ⟨p,c,hp,hcorr,hh⟩ := productive_native_landing path hba (.keyPlain hg hf) hs
      have hqa : a=skipSep (surf i s) := haStop.symm.trans hba.aligned
      have hfree := body_free path hdoc hpos hp hcorr hqa (plain_one_strict hg) hrl
      obtain ⟨ha,hh⟩ := run_key_plain_held path hba hmode hlin hg hf hfree hs
      exact .inr (.keyAt ha (.held hh) (hlin.trans (plain_one hg)) hrest)

lemma finish_pair {i : String} {s z : ScannerState} {A : Warrant} {key colon after b e : SurfPos} {ev : List Event}
    (route : Route i s z) (doc : DocumentWindow i b e) (pos : InBody i s b)
    (hk : TImplicitKey key colon ev) (hc : colonAt colon=true) (hl : GLit ':' colon after)
    (hend : e.chars.length≤after.chars.length) (h : PairCut i s A key colon)
    (hi : s.inFlow=true → (skipSep (surf i s)).chars.length<b.chars.length) :
    Arrive i z b (add A (.implicitValue key colon)) after .armed := by
  obtain ⟨path,rest,stop,bad⟩ := route
  induction rest with
  | nil =>
    cases h with
    | keyAt hb _ hl' hp =>
      apply False.elim
      apply bad hb.depth
      rcases key_next hp hb hl' with ⟨hbc,_⟩|⟨_,_,ha,_,hp,ht⟩
      · exact .source doc pos hend hbc (.explicitColon hl hc)
      · exact .source doc pos (Nat.le_trans (Nat.le_trans hend (glit_suffix hl).length_le)
          (key_suffix ht).length_le) ha (KeyProductive.source hp)
    | flowAt h _ _ _ hp =>
      have hf : _ := collection_depth path h
      exact (stop ⟨_,_,_,doc,hi (by simp [ScannerState.inFlow]; omega),
        Nat.le_trans (Nat.le_trans hend (glit_suffix hl).length_le) (key_suffix hp).length_le,h⟩).elim
  | @cons s u z hs hr ih =>
    have ht := advance_body_inside path pos hs
    refine Or.elim (a:=AtBoundary i u (add A (.implicitValue key colon)) after ∧ u.simpleKeyAllowed=true) (b:=PairCut i u A key colon) ?_ ?_ ?_
    · cases h with
      | keyAt hb hm hline hp => exact step_pair path doc pos hk hc hl hb hm hline hp hend hs
      | flowAt h he hpark hline hp =>
        have hf : s.inFlow=true := by have := collection_depth path h; simp [ScannerState.inFlow]; omega
        have hlen := Nat.le_trans (Nat.le_trans hend (glit_suffix hl).length_le) (key_suffix hp).length_le
        right
        rcases step_key_collection path h he hpark hline doc (hi hf) hlen hs with ⟨hb,hh⟩|⟨h',he',hp'⟩
        · exact .keyAt hb (.held hh) hline hp
        · exact .flowAt h' he' hp' hline hp
    · exact fun ⟨hb,ha⟩ => ⟨_,⟨.step path hs,hr,stop,bad⟩,.inr ht,hb,ha⟩
    · exact fun h' => ih (.inr ht) h' (fun _ => ht) (.step path hs) stop bad

lemma Run.implicitPair {A : Warrant} {key colon after : SurfPos} {ev : List Event}
    (hk : TImplicitKey key colon ev) (hc : colonAt colon=true) (hl : GLit ':' colon after) :
    Run A (add A (.implicitValue key colon)) key after .entry .armed := by
  refine ⟨(glit_suffix hl).trans (tImplicitKey_suffix hk),?_⟩
  intro i s z b e route doc pos hb hm hend
  have hh : key.chars.head?≠some '#' := by
    obtain ⟨c,cs,col,rfl,_,hh⟩ := (key_head hk).mono (fun _ _ => flowP_ns)
    simpa using hh
  have hf := Entry.fresh hm route.path ((key_start_stop hk).symm.trans hb.aligned) hh
  exact finish_pair route doc pos hk hc hl hend
    (.keyAt hb (.fresh rfl hf) (.refl _) (original_key_program hk hc))
    (by simp [ScannerState.inFlow,hb.depth])

#print axioms Run.implicitPair
end L4YAML.Tests.Guards.GrammarRoute
