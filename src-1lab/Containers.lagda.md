```agda
module Containers where

open import 1Lab.Prelude hiding (I)
```

# containers and fording

This post is an attempt to collect my thoughts about the various
~~ways to cross a river~~
kinds of containers and the translations between them.

Recall the general yoga: an ordinary container has a type of *shapes*
$S$ and a family of *positions* $P$ indexed over the shapes, and gives
rise to a *polynomial endofunctor* $X \mapsto \sum_{s : S} X^{P_s}$ whose
initial algebra is known as the *$W$-type* associated with that container.^[See
[`Data.Wellfounded.W`](https://1lab.dev/Data.Wellfounded.W.html#inductive-types-are-initial-algebras) for more details.]

```agda
record C {ℓ} : Type (lsuc ℓ) where
  field
    S : Type ℓ
    P : S → Type ℓ

  data W : Type ℓ where
    sup : (s : S) (f : P s → W) → W

-- Example: natural numbers
ℕ-C : C
ℕ-C .C.S = Bool
ℕ-C .C.P true  = ⊤ -- suc  : ℕ → ℕ
ℕ-C .C.P false = ⊥ -- zero : ℕ
ℕ = C.W ℕ-C
```

## fibred and indexed containers

Generalising this to indexed inductive types (a.k.a. inductive families)
yields *indexed containers*, but for our purposes we will split this into
two notions, distinguishing between families *fibred* over $I$ (given by
a map $S \to I$) and families *indexed* over $I$ (given by a map $I \to
\mathcal{U}$).

An **$I$-fibred container** has shapes and positions fibred over a type
of indices $I$, and defines a *dependent polynomial endofunctor* on the slice
category over $I$ whose initial algebra we call a *fibred $W$-type*.^[Note
that the $W$-type itself is indexed over $I$, but this refers to the container
it came from.]

```agda
record FC {ℓ} (I : Type ℓ) : Type (lsuc ℓ) where
  field
    S : Type ℓ
    P : S → Type ℓ
    q : (s : S) → P s → I
    r : S → I

  data W : I → Type ℓ where
    sup : (s : S) (f : (p : P s) → W (q s p)) → W (r s)

-- Example: identity types
module _ (A : Type) where
  Id-FC : FC (A × A)
  Id-FC .FC.S = A
  Id-FC .FC.P _ = ⊥
  Id-FC .FC.q _ ()
  Id-FC .FC.r a = a , a -- refl : (a : A) → a ≡ a
  Id = FC.W Id-FC

  module _ (a : A) where
    BasedId-FC : FC A
    BasedId-FC .FC.S = ⊤
    BasedId-FC .FC.P _ = ⊥
    BasedId-FC .FC.q _ ()
    BasedId-FC .FC.r _ = a -- refl : a ≡ a
    BasedId = FC.W BasedId-FC
```

An **$I$-indexed container** similarly has shapes and positions indexed
over $I$ and defines an *indexed $W$-type*.

```agda
record IC {ℓ} (I : Type ℓ) : Type (lsuc ℓ) where
  field
    S : I → Type ℓ
    P : ∀ i → S i → I → Type ℓ

  data W : I → Type ℓ where
    sup : (i : I) (s : S i) (f : ∀ j → P i s j → W j) → W i
```

The index $i : I$ can also be seen as a "non-uniform" (or "non-regular")
parameter (more on this below). Note that this is distinct from working
in the slice over $I$ (i.e. in a `module _ (i : I)`), since $i$ would
then not be allowed to vary in recursive positions.

```agda
  data WNU (i : I) : Type ℓ where
    sup : (s : S i) (f : ∀ j → P i s j → WNU j) → WNU i
```

```agda
-- Example: accessibility
module _ (A : Type) (_<_ : A → A → Type) where
  Acc-IC : IC A
  Acc-IC .IC.S a = ⊤
  Acc-IC .IC.P a _ a' = a' < a -- acc : (∀ a' → a' < a → Acc a') → Acc a
  Acc = IC.W Acc-IC
```

Identity types cannot be expressed in this way: for non-recursive indexed
containers, $W$ is just $S$. The power of *fibred* $W$-types in this
regard is that they perform a kind of "fibrant replacement" of the family
of shapes; see also [What's special about identity types](https://homotopytypetheory.org/2011/04/18/whats-special-about-identity-types/).

## translating between containers

```agda
module _ {ℓ} (I : Type ℓ) where
```

If we do already have identity types, we can translate between fibred
and indexed containers in a way that preserves the associated dependent
polynomial endofunctor.^[Assuming univalence, this translation is an equivalence.]
One direction sends the map $r : S → I$ to its family of fibres and
similarly for positions. This is sometimes referred to as "fording"
[@mcbride2000, § 3.5], because of what it does to constructors: you can
have any index, as long as it's equal to $r(s)$.

```agda
  ford : FC I → IC I
  ford fc = record where
    open FC fc
    S i = fibre r i
    P i (s , _) j = fibre (q s) j
```

The other direction is given by $Σ$-types.

```agda
  unford : IC I → FC I
  unford ic = record where
    open IC ic
    S = Σ I S
    P (i , s) = Σ I (P i s)
    q _ = fst
    r = fst
```

<details open>
<summary>I am legally required to tell you about size issues</summary>

Here we are assuming that shapes, positions and indices all live in the
same universe. In general, if the indices form a large type, we might hope
that the resulting $W$-type still be as small as the shapes and positions.
For fibred containers, this is impossible: recalling the `BasedId` example
from earlier, this would make every identity type small, but in a univalent
setting there are large identity types (see
[this thread](https://mattecapu.github.io/ct-zulip-archive/stream/229952-theory.3A-type-theory/topic/Identity.20type.20in.20lower.20universe.3F.html)
on the Category Theory Zulip). This is why Mikan complains if you try to
define an indexed data type with a signature like
`Type → Type`.^[Confusingly, in Agda, large indices are also disallowed
`--without-K`, but there is also a flag `--large-indices` which controls
whether *forced constructor arguments* are ignored for the sort check.
This only makes a difference in the presence of large indices, so that
flag has no effect `--without-K`; the documentation instead claims that
the combination is inconsistent. It would probably have made more sense
to raise an error if both `--large-indices` and `--without-K` are given.]

One situation where it *is* possible to have large indices is for a
container whose *shapes* are indexed but whose *positions* are fibred.
Bruno Barras's habilitation thesis [-@barras2012, § 8.6.1] shows how to
translate such a container into one that is *parametrised* over the old
indices and *fibred* over a small type of "paths", so that the resulting
$W$-type is small (see also [this blog post](https://gallais.github.io/blog/non-regular-parameters.html)).
This justifies Mikan accepting a variant of `WNU` above where $P$ is fibred,
indices are large, and the target sort is small:

```agda
  module _ (S : I → Type) (P : ∀ i → S i → Type) (q : ∀ i s → P i s → I) where
    data WNU' (i : I) : Type {- this is small! -} where
      sup : (s : S i) (f : (p : P i s) → WNU' (q i s p)) → WNU' i
```
</details>

For *non-recursive* inductive families, an $I$-fibred container is just
a map $r : S → I$, and the corresponding indexed $W$-type has a uniform
parameter <small>(in other words, the dependent polynomial endofunctor
associated to a non-recursive indexed container is constant, hence
actually a polynomial endofunctor in the slice over $I$)</small>, so fording
is all that's needed to eliminate indices in that case.

In general, the reduction from indexed (or fibred) $W$-types to $W$-types
involves taking a (coreflexive) equaliser between two $W$-types.
The following is based on a talk by Christian Sattler [-@sattler2015];
see there for details.

```agda
  module W→WF (fc : FC I) where
    open FC fc hiding (W)

    c : C
    c .C.S = S
    c .C.P = P

    c' : C
    c' .C.S = I × S
    c' .C.P (i , s) = P s

    u : C.W c → C.W c'
    u (C.sup s f) = C.sup (r s , s) λ p → u (f p)

    d : I → C.W c → C.W c'
    d i (C.sup s f) = C.sup (i , s) λ p → d (q s p) (f p)

    rfl : C.W c' → C.W c
    rfl (C.sup (_ , s) f) = C.sup s λ p → rfl (f p)

    rfl-u : ∀ w → rfl (u w) ≡ w
    rfl-u (C.sup s f) = ap (C.sup s) (ext λ _ → rfl-u _)

    rfl-d : ∀ i w → rfl (d i w) ≡ w
    rfl-d i (C.sup s f) = ap (C.sup s) (ext λ _ → rfl-d _ _)

    WF : I → Type ℓ
    WF i = Σ[ w ∈ C.W c ]
           Σ[ p ∈ u w ≡ d i w ]
           ap rfl p ≡ rfl-u w ∙ sym (rfl-d i w)
```

-------------------
<div id=refs></div>
