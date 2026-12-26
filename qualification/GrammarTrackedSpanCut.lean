import GrammarTrackedSpanGrammar
import GrammarOriginLedger
open L4YAML L4YAML.Surface
open L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Tests.Guards.GrammarTrackedSpanTape
open L4YAML.Tests.Guards.GrammarRoleTape (Role)
open L4YAML.Tests.Guards.GrammarRoleCut (RoleRel)
open L4YAML.Tests.Guards.GrammarEntryPhaseTape (Fragment)
namespace L4YAML.Tests.Guards.GrammarTrackedSpanCut

/-- One scan can only introduce an origin at the current significant byte
and current collection depth, or discharge an origin at its own colon.
All other live origins remain in the remaining derivation. -/
def Delta (depth : Nat) (q : SurfPos) (role : Role) (before after : List Origin) : Prop :=
  (∀ n ∈ after, n ∈ before ∨ (n.depth = depth ∧ n.start = q ∧ role = .fresh ∧ KeyHead q)) ∧
  (∀ n ∈ before, n ∈ after ∨ (n.depth = depth ∧ n.colon = q))

lemma Delta.same (d : Nat) (q : SurfPos) (role : Role) (xs : List Origin) : Delta d q role xs xs :=
  ⟨fun _ h => .inl h,fun _ h => .inl h⟩
lemma Delta.keep {d q role xs ys} (h : Delta d q role xs ys) (n : Origin) : Delta d q role (n::xs) (n::ys) := by
  constructor <;> intro x hx <;> rcases List.mem_cons.mp hx with rfl | hx
  · exact .inl (by simp)
  · rcases h.1 x hx with h | h
    · exact .inl (by simp [h])
    · exact .inr h
  · exact .inl (by simp)
  · rcases h.2 x hx with h | h
    · exact .inl (by simp [h])
    · exact .inr h
lemma Delta.start {d q role ys} (h : Delta d q role [] ys) (n : Origin)
    (hd : n.depth=d) (hq : n.start=q) (hr : role = .fresh) (hh : KeyHead q) : Delta d q role [] (n::ys) := by
  refine ⟨?_,fun _ h => by simp at h⟩
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact .inr ⟨hd,hq,hr,hh⟩
  · exact h.1 x hx
lemma Delta.finish {d q role ys} (h : Delta d q role [] ys) (n : Origin)
    (hd : n.depth=d) (hq : n.colon=q) : Delta d q role [n] ys := by
  refine ⟨?_,?_⟩
  · intro x hx
    rcases h.1 x hx with h | h
    · simp at h
    · exact .inr h
  · intro x hx
    simp at hx
    subst x
    exact .inr ⟨hd,hq⟩

lemma colon_not_idle {k f : SurfPos} (h : GLit ':' k f) : skipSep k ≠ skipSep f := by
  cases h with
  | mk rest col =>
    intro h
    have he := congrArg (fun p : SurfPos => p.chars.length) h
    have hl : (skipSep ⟨rest,col+1⟩).chars.length ≤ rest.length := (skip_suffix _ _ _).length_le
    simp [skipSep,skip] at he hl
    omega

/-- The source zipper is now exact about the entire live-origin lifecycle,
not merely about notes encountered on the next fragment. -/
theorem next {s f : SurfPos} {a b ps qs : List Bool} {u v : Role} {live : List Origin} {floor : Nat} {lock : Bool}
    (h : Tape s f a b u v ps qs live floor lock) :
    (a=b ∧ ps=qs ∧ RoleRel a u v ∧ skipSep s=skipSep f ∧ live=[]) ∨
    ∃ r k x y rs nextLive, RoleRel a u x ∧ (skipSep s).chars ≠ [] ∧
      Fragment (skipSep s) r a k x y ps rs ∧ Tape r f k b y v rs qs nextLive floor lock ∧
      Delta a.length (skipSep s) x live nextLive ∧ (lock = true → QuietAt floor a k x y ps rs) ∧
      (∀ n ∈ nextLive, QuietAt n.depth a k x y ps rs) := by
  induction h with
  | nil _ => exact .inl ⟨rfl,rfl,Or.inr rfl,rfl,rfl⟩
  | atom h ha hb hquiet =>
    rcases L4YAML.Tests.Guards.GrammarEntryPhaseCut.fragment_next h with h0 | ⟨hf,hn⟩
    · exact .inl ⟨h0.1,h0.2.1,h0.2.2.1,h0.2.2.2,rfl⟩
    · exact .inr ⟨_,_,_,_,_,[],Or.inr rfl,by rw [hf]; exact hn,by rw [hf]; exact h,.nil hb,Delta.same _ _ _ _,hquiet,by simp⟩
  | append hl hr ih1 ih2 =>
    rcases ih1 with ⟨rfl,rfl,hsync,hskip,rfl⟩ | ⟨r,k,x,y,rs,ls,hrel,hn,hf,ht,hd,hquiet,hnotes⟩
    · rcases ih2 with ⟨rfl,rfl,hsync',hh,_⟩ | ⟨r,k,x,y,rs,ls,hrel,hn,hf,ht,hd,hquiet,hnotes⟩
      · exact .inl ⟨rfl,rfl,hsync.trans hsync',hskip.trans hh,rfl⟩
      · rw [←hskip] at hn hf hd
        exact .inr ⟨r,k,x,y,rs,ls,hsync.trans hrel,hn,hf,ht,hd,hquiet,hnotes⟩
    · exact .inr ⟨r,k,x,y,rs,ls,hrel,hn,hf,.append ht hr,hd,hquiet,hnotes⟩
  | @pending origin k f owner u v w ps qs rs floor lock hrole hne hkey hhead hspan hline hcol hl hr hfloor hlock ih1 ih2 =>
    rcases ih1 with ⟨_,rfl,hsync,hskip,_⟩ | ⟨r,d,x,y,ts,ls,hrel,hn,hf,ht,hd,hquiet,hnotes⟩
    · rcases ih2 with ⟨_,_,_,hh,_⟩ | ⟨r,d,x,y,ts,ls,hrel,hn,hf,ht,hd,hquiet,hnotes⟩
      · exact False.elim (colon_not_idle hcol hh)
      · rw [←hskip] at hn hf hd
        exact .inr ⟨r,d,x,y,ts,ls,hsync.trans hrel,hn,hf,ht.lower hfloor (fun h => .inr (hlock h)),hd,by intro h he; have := hlock h; omega,hnotes⟩
    · let n : Origin := ⟨owner.length,origin,k⟩
      exact .inr ⟨r,d,x,y,ts,n::ls,hrel,hn,hf,.started hne hhead hspan hline hcol ht hr hfloor hlock,
        Delta.start hd n rfl hhead.symm ((hrel.resolve_left hne).symm.trans hrole) (hhead.symm ▸ hkey),
        by intro h he; have := hlock h; omega, by intro m hm; rcases List.mem_cons.mp hm with rfl | hm; exact hquiet rfl; exact hnotes m hm⟩
  | @started origin s k f a b u v w ps qs rs live floor lock hne hhead hspan hline hcol hl hr hfloor hlock ih1 ih2 =>
    rcases ih1 with ⟨rfl,rfl,hsync,hskip,rfl⟩ | ⟨r,d,x,y,ts,ls,hrel,hn,hf,ht,hd,hquiet,hnotes⟩
    · rcases ih2 with ⟨_,_,_,hh,_⟩ | ⟨r,d,x,y,ts,ls,hrel,hn,hf,ht,hd,hquiet,hnotes⟩
      · exact False.elim (colon_not_idle hcol hh)
      · have he : skipSep k = k := by cases hcol; simp [skipSep,skip]
        rw [←hskip] at hn hf hd
        exact .inr ⟨r,d,x,y,ts,ls,hsync.trans hrel,hn,hf,ht.lower hfloor (fun h => .inr (hlock h)),
          Delta.finish hd ⟨a.length,origin,k⟩ rfl (he.symm.trans hskip.symm),
          by intro h he; have := hlock h; omega,hnotes⟩
    · exact .inr ⟨r,d,x,y,ts,_,hrel,hn,hf,.started hne hhead hspan hline hcol ht hr hfloor hlock,Delta.keep hd _,
        by intro h he; have := hlock h; have := hl.bounds.1; omega,
        by intro m hm; rcases List.mem_cons.mp hm with rfl | hm; exact hquiet rfl; exact hnotes m hm⟩

/-- At any non-colon source fragment no already-started key can disappear.
This is independent of native implementation choices. -/
theorem retained_at_noncolon {s f : SurfPos} {a b ps qs : List Bool} {u v x : Role} {ls ts : List Origin} {floor : Nat} {lock : Bool}
    (h : Tape s f a b u v ps qs ls floor lock) {q : SurfPos}
    (hd : Delta a.length q x ls ts) (hc : q.chars.head? ≠ some ':') :
    ∀ n ∈ ls, n ∈ ts := by
  intro n hn
  rcases hd.2 n hn with he | ⟨_,he⟩
  · exact he
  · have hh := (h.live_bounds n hn).2.2.2.1
    rw [he] at hh
    exact False.elim (hc hh)

/-- A closing bracket cannot leave a live key in the frame it pops. A
surviving origin would otherwise be deeper than the residual grammar. -/
theorem no_live_at_close {s f r q : SurfPos} {a b k ps qs rs : List Bool} {u v x y : Role}
    {ls ts : List Origin} {floor : Nat} {lock : Bool}
    (h : Tape s f a b u v ps qs ls floor lock) (ht : Tape r f k b y v rs qs ts floor lock)
    (hd : Delta a.length q x ls ts) (hc : q.chars.head? ≠ some ':')
    (hpop : k.length < a.length) : ∀ n ∈ ls, n.depth ≠ a.length := by
  intro n hn he
  have hkeep := retained_at_noncolon h hd hc n hn
  have hbound := (ht.live_bounds n hkeep).2.2.1
  omega

/-- Actual original implicit key heads rule out scanner indicator dispatch
at a fresh key start. They may start with ':' or '?' only as plain text. -/
lemma key_head_no_question {q : SurfPos} (h : KeyHead q)
    (hc : q.chars.head? = some '?') (hb : q.chars[1]?.all L4YAML.CharPredicates.isBlankBool = true) : False := by
  obtain ⟨chars,col⟩ := q
  cases chars with
  | nil => simp at hc
  | cons c rest =>
    simp at hc; subst c
    simp [KeyHead] at h
    obtain ⟨ctx,hctx,h⟩ := h
    simp only [ContentHead] at h
    rcases h with ⟨_,hi⟩ | ⟨_,nx,r,rfl,hs⟩ | h | h | h | h
    · exact hi (by decide)
    · simp at hb
      exact L4YAML.Proofs.StructureProduction.blank_to_not_nsChar hb (plainSafe_nsChar hs)
    all_goals simp at h

lemma key_head_no_colon {q : SurfPos} (h : KeyHead q)
    (hc : q.chars.head? = some ':')
    (hb : L4YAML.Tests.Guards.GrammarAlignedEntryPhase.SourceColonFollower q) : False := by
  obtain ⟨chars,col⟩ := q
  cases chars with
  | nil => simp at hc
  | cons c rest =>
    simp at hc; subst c
    simp [KeyHead] at h
    obtain ⟨ctx,hctx,h⟩ := h
    simp only [ContentHead] at h
    rcases h with ⟨_,hi⟩ | ⟨_,nx,r,rfl,hs⟩ | h | h | h | h
    · exact hi (by decide)
    · simp [L4YAML.Tests.Guards.GrammarAlignedEntryPhase.SourceColonFollower] at hb
      rcases hb with hb | hb
      · exact L4YAML.Proofs.StructureProduction.blank_to_not_nsChar hb (plainSafe_nsChar hs)
      · exact plainSafe_flow hctx hs ((isFlowIndicator_iff nx).mp hb)
    all_goals simp at h

lemma key_head_no_comma {q : SurfPos} (h : KeyHead q) (hc : q.chars.head? = some ',') : False := by
  rcases h with he | he | he | ⟨ctx,_,he⟩
  all_goals try simp [hc] at he
  obtain ⟨ch,rest,col,rfl,_,_,_,hneq,_,_,_,_,_⟩ := contentHead_facts he
  simp at hc
  exact hneq hc

lemma no_new_at_indicator {d q role ls ts} (hd : Delta d q role ls ts)
    (h : ¬ KeyHead q) : ∀ n ∈ ts, n ∈ ls := by
  intro n hn
  rcases hd.1 n hn with he | ⟨_,_,_,he⟩
  · exact he
  · exact False.elim (h he)

/-- No key survives a comma at its own depth, because its remaining body
must be quiet there while the comma resets the entry to fresh. -/
lemma no_live_after_comma {a : List Bool} {x : Role} {ps qs : List Bool} {ls : List Origin}
    (h : ∀ n ∈ ls, QuietAt n.depth a a x .fresh ps qs) (hf : x ≠ .fresh) :
    ∀ n ∈ ls, n.depth ≠ a.length := by
  intro n hn he
  exact hf ((h n hn he.symm rfl).2 rfl)

/-- No key survives a colon at its own depth, because the colon changes
that entry's phase; it can only be its own discharge or a nested colon. -/
lemma no_live_after_colon {a : List Bool} {x : Role} {ps : List Bool} {ls : List Origin}
    (h : ∀ n ∈ ls, QuietAt n.depth a a x .mid (false::ps) (true::ps)) :
    ∀ n ∈ ls, n.depth ≠ a.length := by
  intro n hn he
  have hh := (h n hn he.symm rfl).1
  simp at hh

#print axioms no_live_after_comma
#print axioms no_live_after_colon
#print axioms key_head_no_question
#print axioms key_head_no_colon
#print axioms key_head_no_comma
#print axioms retained_at_noncolon
#print axioms no_live_at_close
#print axioms next
end L4YAML.Tests.Guards.GrammarTrackedSpanCut
