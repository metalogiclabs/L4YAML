import Tests.Guards.Proofs.OwedStepSplit
import Tests.Guards.Proofs.OwedHere
import L4YAML.Proofs.Serialization.TraceOf.UniqueDoc
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.CouplingBridge L4YAML.Proofs.ScannerCoupling
namespace L4YAML.Tests.Guards.OwedSeedClosure
set_option maxHeartbeats 5000000

lemma star_snoc {P : TRel} {a b c : SurfPos} {e f : List Event}
    (h : TStar P a b e) (q : P b c f) : TStar P a c (e ++ f) := by
  induction h with
  | nil s => simpa using (TStar.cons s c c f [] q (.nil c))
  | cons _ _ _ _ _ h₁ h₂ ih =>
    rw [List.append_assoc]
    exact .cons _ _ _ _ _ h₁ (ih q)

lemma rest_snoc {a b c : SurfPos} {e f : List Event}
    (h : Rest a b e) (q : StreamStep b c f) : Rest a c (e ++ f) := by
  cases h with
  | mk _ _ _ _ _ h₁ h₂ =>
    rw [List.append_assoc]
    exact .mk _ _ _ _ _ h₁ (star_snoc h₂ q)

lemma stream_split {s f : SurfPos} {ev : List Event} (h : TLYamlStream s f ev) :
    ∃ a b e₁ e₂, SLDocumentPrefix s a ∧ TOpt TLAnyDocument a b e₁ ∧ Rest b f e₂ := by
  induction h with
  | single s a b f e₁ e₂ hp ho hs =>
    exact ⟨a,b,e₁,e₂ ++ [],hp,ho,.mk _ _ _ _ _ hs (.nil _)⟩
  | suffixContinue s s₁ s₂ s₃ s₄ f e₀ e₁ e₂ e₃ _ hp hc ho hs ih =>
    obtain ⟨a,b,p,q,hpre,hdoc,hrest⟩ := ih
    have hstep : StreamStep s₁ f (e₁ ++ ([] ++ (e₂ ++ e₃))) :=
      .left _ _ _ (.mk _ _ _ _ _ hp (.mk _ _ _ _ _ ⟨hc,rfl⟩ (.mk _ _ _ _ _ ho hs)))
    exact ⟨a,b,p,_,hpre,hdoc,rest_snoc hrest hstep⟩
  | implicitContinue s s₁ s₂ s₃ f e₀ e₁ e₂ _ hc ho hs ih =>
    obtain ⟨a,b,p,q,hpre,hdoc,hrest⟩ := ih
    have hstep : StreamStep s₁ f ([] ++ (e₁ ++ e₂)) :=
      .right _ _ _ (.mk _ _ _ _ _ ⟨hc,rfl⟩ (.mk _ _ _ _ _ ho hs))
    exact ⟨a,b,p,_,hpre,hdoc,rest_snoc hrest hstep⟩

lemma step_chain {a b f : SurfPos} {e ev : List Event}
    (h : StreamStep a b e) (t : Chain false b f ev) : Chain false a f (e ++ ev) := by
  cases h with
  | left _ _ _ h =>
    cases h with
    | mk _ _ _ _ _ hp h =>
      cases h with
      | mk _ _ _ _ _ hc h =>
        obtain ⟨hc,rfl⟩ := hc
        cases h with
        | mk _ _ _ _ _ ho hs =>
          simp only [List.nil_append,List.append_assoc]
          exact Chain.plusF hp (Chain.comments hc (Chain.optAny ho (Chain.suffixesF hs t)))
  | right _ _ _ h =>
    cases h with
    | mk _ _ _ _ _ hc h =>
      obtain ⟨hc,rfl⟩ := hc
      cases h with
      | mk _ _ _ _ _ ho hs =>
        simp only [List.nil_append,List.append_assoc]
        exact Chain.comments hc (Chain.optExplicit ho (Chain.suffixesF hs t))

lemma steps_chain {a b f : SurfPos} {e ev : List Event}
    (h : TStar StreamStep a b e) (t : Chain false b f ev) : Chain false a f (e ++ ev) := by
  induction h with
  | nil => exact t
  | cons _ _ _ _ _ hp _ ih =>
    rw [List.append_assoc]
    exact step_chain hp (ih t)

lemma rest_chain {a b : SurfPos} {ev : List Event} (h : Rest a b ev) : Chain false a b ev := by
  cases h with
  | mk _ _ _ _ _ hs ht =>
    have h := Chain.suffixesF hs (steps_chain ht (.nil false _))
    simpa using h

lemma seed_head (i : String) :
    Head i (scanSeed i) = TSeq (Lift SLDocumentPrefix) (TOpt TLAnyDocument) := by
  unfold scanSeed
  split
  · simp only [ScannerState.consumeBOM,ScannerState.advance]
    repeat' split
    all_goals rfl
  · rfl

lemma seed_levels (i : String) : levelsOf (scanSeed i) = [] := by
  unfold levelsOf scanSeed
  split
  · simp only [ScannerState.consumeBOM,ScannerState.advance]
    repeat' split
    all_goals rfl
  · rfl

lemma seed_not_pending (i : String) : ¬ Pending (scanSeed i) := by
  unfold scanSeed
  split
  · simp only [ScannerState.consumeBOM,ScannerState.advance]
    repeat' split
    all_goals exact fun h => h rfl
  · exact fun h => h rfl

lemma seed_cursor_of_split (i : String) {a b f : SurfPos} {e₁ e₂ : List Event}
    (hp : SLDocumentPrefix (surf i (scanSeed i)) a)
    (ho : TOpt TLAnyDocument a b e₁) (hr : Rest b f e₂)
    (hf : f.chars = []) : Cursor i (scanSeed i) := by
  refine ⟨f,e₁ ++ e₂,?_,hf⟩
  rw [seed_head,seed_levels]
  exact .mk _ _ _ _ _ (.mk _ _ _ [] e₁ ⟨hp,rfl⟩ ho)
    (.mk _ _ _ [] e₂ ⟨rfl,rfl⟩ hr)
lemma owed_seed_all : OwedSeed := by
  intro i hm
  obtain ⟨ev,col,hstream⟩ := hm
  refine ⟨owed_indent (.seed),owed_flow (.seed),?_,fun h => (seed_not_pending i h).elim⟩
  obtain ⟨a,b,e₁,e₂,hpre,hdoc,hrest⟩ := stream_split hstream
  by_cases hb : ((ScannerState.mk' i).emit .streamStart).peek? = some '\uFEFF'
  · have hc0 := initial_corr i i.toList (chars_from_zero_toList i)
    have hc : ScannerSurfCorr ((ScannerState.mk' i).emit .streamStart) ⟨i.toList,0⟩ :=
      ⟨hc0.chars_from,hc0.col_eq,hc0.end_eq,hc0.input_prefix,hc0.indent_cols_nonneg,hc0.line_col⟩
    obtain ⟨rest,hs⟩ := peek_some_chars _ _ _ hc hb
    change i.toList = '\uFEFF' :: rest at hs
    have hc' : ScannerSurfCorr ((ScannerState.mk' i).emit .streamStart) ⟨'\uFEFF'::rest,0⟩ := by rwa [←hs]
    have ha := advance_non_newline_corr _ '\uFEFF' rest hc' (peek_some_hasMore _ _ hb) (by decide) (by decide)
    have hsi := L4YAML.Tests.Guards.OwedHere.surf_of_corr
      (i := i) (s := ((ScannerState.mk' i).emit .streamStart).advance)
      (by rw [advance_input]; rfl) ha
    have hchars := congrArg SurfPos.chars hsi
    have hsurf : surf i (scanSeed i) = ⟨rest,0⟩ := by
      unfold scanSeed
      rw [hb]
      change SurfPos.mk (dropBytes i.toList ((ScannerState.mk' i).emit .streamStart).advance.offset) 0 = ⟨rest,0⟩
      exact congrArg (fun cs => SurfPos.mk cs 0) hchars
    rw [hs] at hpre
    cases hpre with
    | comments _ _ hg =>
      have hchain := Chain.optAny hdoc (rest_chain hrest)
      exfalso
      refine chain_noBom docDet hchain rfl ?_
      rw [←gstar_slComment_skip hg]
      exact ⟨'\uFEFF',rest,0,by simp +decide [skipSep,skip],rfl⟩
    | bom _ _ _ hg =>
      exact seed_cursor_of_split i (by rw [hsurf]; exact .comments _ _ hg) hdoc hrest rfl
  · have hsurf : surf i (scanSeed i) = ⟨i.toList,0⟩ := by
      unfold scanSeed
      split
      · contradiction
      · unfold surf surfAt
        cases h : i.toList <;> rfl
    exact seed_cursor_of_split i (by rwa [hsurf]) hdoc hrest rfl
#print axioms owed_seed_all

/-- Once the step is supplied, every prefix of a member inherits the named
invariant from the now-paid seed; no extra seed premise is needed. -/
lemma owed_of_prefix (step : L4YAML.Tests.Guards.OwedStepSplit.OwedStepFree)
    {i : String} {s : ScannerState} (m : ∃ ev, TraceOf i ev) (path : ScanPrefix i s) : Owed i s := by
  induction path with
  | seed => exact owed_seed_all i m
  | step path h ih => exact step _ _ _ m path ih h

lemma cursor_of_open_leaves
    (openLeaves : ∀ f a, L4YAML.Tests.Guards.OwedStepSplit.payment f a = .open →
      L4YAML.Tests.Guards.OwedStepSplit.Leaf f a)
    {i : String} {s : ScannerState} (m : ∃ ev, TraceOf i ev) (path : ScanPrefix i s) :
    Cursor i s :=
  (owed_of_prefix (L4YAML.Tests.Guards.OwedStepSplit.owedStepFree_of_open openLeaves) m path).here
#print axioms cursor_of_open_leaves

end L4YAML.Tests.Guards.OwedSeedClosure

