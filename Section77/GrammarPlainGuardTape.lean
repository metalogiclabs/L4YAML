import GrammarContextTape
open L4YAML L4YAML.Surface
open L4YAML.Tests.Guards.GrammarContextTape (Neutral inside)
namespace L4YAML.Tests.Guards.GrammarPlainGuardTape

/-- Refinements of plain-scalar evidence can be changed independently of
the typed lexical transport machinery. -/
abbrev PlainGuard := Nat → YamlContext → SurfPos → SurfPos → Prop

inductive Fragment (G : PlainGuard) : SurfPos → SurfPos → List Bool → List Bool → Prop where
  | neutral {s m stack} : Neutral s m → Fragment G s m stack stack
  | plain {n c s m stack} : SNsPlain n c s m → (!stack.isEmpty) = inside c →
      G n c s m → Fragment G s m stack stack
  | seqOpen {s m stack} : GLit '[' s m → Fragment G s m stack (true :: stack)
  | seqClose {s m stack} : GLit ']' s m → Fragment G s m (true :: stack) stack
  | mapOpen {s m stack} : GLit '{' s m → Fragment G s m stack (false :: stack)
  | mapClose {s m stack} : GLit '}' s m → Fragment G s m (false :: stack) stack

inductive Tape (G : PlainGuard) : SurfPos → SurfPos → List Bool → List Bool → Prop where
  | nil {s stack} : Tape G s s stack stack
  | atom {s m a b} : Fragment G s m a b → Tape G s m a b
  | append {s m f a b c} : Tape G s m a b → Tape G m f b c → Tape G s f a c

lemma erase_fragment {G : PlainGuard} {s m a b} (h : Fragment G s m a b) :
    L4YAML.Tests.Guards.GrammarContextTape.Fragment s m a b := by
  cases h with
  | neutral h => exact .neutral h
  | plain h hc _ => exact .plain h hc
  | seqOpen h => exact .seqOpen h
  | seqClose h => exact .seqClose h
  | mapOpen h => exact .mapOpen h
  | mapClose h => exact .mapClose h

lemma erase_tape {G : PlainGuard} {s m a b} (h : Tape G s m a b) :
    L4YAML.Tests.Guards.GrammarContextTape.Tape s m a b := by
  induction h with
  | nil => exact .nil
  | atom h => exact .atom (erase_fragment h)
  | append _ _ h1 h2 => exact .append h1 h2

#print axioms erase_tape
end L4YAML.Tests.Guards.GrammarPlainGuardTape
