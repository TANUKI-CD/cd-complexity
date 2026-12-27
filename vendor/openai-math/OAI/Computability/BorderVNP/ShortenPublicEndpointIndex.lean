-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.PackedDeckMean
import OAI.Computability.BorderVNP.ShortenEpochProfileRecords
import OAI.Computability.BorderVNP.ShortenStaticOldRows
import OAI.Computability.BorderVNP.CoverDeckChildFrames
import OAI.Computability.BorderVNP.PackedChoiceMux
import OAI.Computability.RationalHitting.Feasibility
import OAI.Computability.BorderVNP.CrossingCellBoxStaging

-- OAI/Computability/BorderVNP/ShortenPublicPopulation.lean
section

/-! # Counting moved cable widths from sparse public rows

The physical row name stays fixed while its charge bit, width and moved bin are
inputs. A row contributes once even if the cable's slots are shared by several
local computations. An unused row or uncharged cable contributes zero regardless
of its address and payload. One query is made for each legal bin, including empty
bins. No query or source row is allocated for each individual cable bit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicPopulation

open Crossing ParseBatchSort PackedHistogram VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin
open scoped BigOperators

variable {U σ : Type*} {A : Type} {k w : ℕ}

/-- Pin selection from a preceding moved-row frame. Distinct fields may share wires. -/
structure Pins (U σ : Type*) (k w : ℕ) where
  /-- Set only on an occupied, charged row. -/
  active : U → σ
  /-- Numerical address of the moved bin. -/
  key : U → Fin k → σ
  /-- Binary cable width. -/
  width : U → Fin w → σ

variable (p : Pins U σ k w)

private def weight (u : U) (j : Fin w) : Expr σ :=
  .and (.input (p.active u)) (.input (p.width u j))

private theorem zeroValue : ∀ v, value (fun _ : Fin v => false) = 0
  | 0 => rfl
  | v+1 => by simp [value, zeroValue v]

private theorem weight_value (x : σ → Bool) (u : U) :
    wordValue x (weight p u) = if x (p.active u) then value (x ∘ p.width u) else 0 := by
  cases h : x (p.active u) <;> simp [weight,wordValue,StatementCircuit.Expr.eval,h,
    Function.comp_def,zeroValue]

variable [Fintype U] [Fintype A] [Fintype σ]

/-- One sparse batch of additions. Source and query rows are padded jointly. -/
noncomputable def frame (code : A ↪ Fin (2^k)) : Frame σ (A × Fin w) :=
  queries (layout U A) (fun u j => .input (p.key u j)) (weight p) (fun a => fixed (code a))

/-- Gate bound per padded lane in the two sorts and segmented addition. -/
def laneCost (b k w : ℕ) : ℕ :=
  (k+1+w)*3 + ((w+b)+1+k) + b^2*(24*((w+b)+1+k)+1) +
    w*(60*k+16*w+33) + b^2*(24*(w+b)+1)

/-- The sorting width is logarithmic in the number of real rows and legal bins.
Only the linear prefactor depends directly on that row count. -/
theorem frame_size (code : A ↪ Fin (2^k)) :
    let n := Fintype.card U + Fintype.card A
    (frame p code).size ≤ 2*(n+1)*laneCost (Nat.clog 2 n) k w := by
  intro n
  have pad : 2^(Nat.clog 2 n) ≤ 2*(n+1) := by
    by_cases hn : n = 0
    · simp [hn]
    · have := layout_size U A (Nat.pos_of_ne_zero hn)
      change 2^(Nat.clog 2 n) < 2*n at this
      omega
  exact (queries_size (layout U A) (fun u j => .input (p.key u j)) (weight p)
    (fun a => fixed (code a)) 3 (by decide) (fun _ _ => by change 1 ≤ 3; decide)
    (fun _ _ => le_rfl) (fun _ _ => by change 1 ≤ 3; decide)).trans (Nat.mul_le_mul_right _ pad)

variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits) (bin : N.Edge → Option A)
    (slot : N.Edge ↪ U) (code : A ↪ Fin (2^k)) (x : σ → Bool)

omit [Fintype U] [Fintype A] [Fintype σ] in
/-- The relation between the physical moved rows and the mathematical network.
Only a live row has to hold a legal address or a correct width. -/
structure Represents : Prop where
  /-- Exactly the edges assigned a bin are active in their reserved row. -/
  active : ∀ e, x (p.active (slot e)) = (bin e).isSome
  /-- The remaining reserved row names are inactive. -/
  absent : ∀ u, u ∉ Set.range slot → x (p.active u) = false
  /-- The numerical address names the bin of the moved cable. -/
  address : ∀ e a, bin e = some a → value (x ∘ p.key (slot e)) = (code a).val
  /-- The active cable's word gives its full width. -/
  width : ∀ e a, bin e = some a → value (x ∘ p.width (slot e)) = N.width e

omit [Fintype A] [Fintype σ] in
private theorem bucket_eq (h : Represents p N bin slot code x) (t : ℕ) :
    (∑ u, if wordValue x (fun j => .input (p.key u j)) = t then wordValue x (weight p u) else 0) =
      ∑ e, if (bin e).any (fun a => decide ((code a).val = t)) then N.width e else 0 := by
  classical
  let g (u : U) := if wordValue x (fun j => .input (p.key u j)) = t then wordValue x (weight p u) else 0
  change ∑ u, g u = _
  rw [← Finset.sum_subset (s₁ := Finset.univ.map slot) (s₂ := Finset.univ)
    (Finset.subset_univ _) (f := g) (by
      intro u _ hu
      have hr : u ∉ Set.range slot := by simpa using hu
      simp [g, weight_value, h.absent u hr])]
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro e _
  cases hb : bin e with
  | none => simp [g,weight_value,h.active,hb]
  | some a =>
    have hk : wordValue x (fun j => .input (p.key (slot e) j)) = (code a).val := h.address e a hb
    simp [g,weight_value,h.active,hb,hk,h.width e a hb]

/-- Every output word equals the bin's integral population in the interval allocator.
The word-fit hypothesis only concerns legal bins. It permits unused numerical keys
and arbitrary stale data at every inactive slot. -/
theorem frame_count (h : Represents p N bin slot code x)
    (fits : ∀ a, SeedIntervals.count N bin a < 2^w) (a : A) :
    value (fun j => (frame p code).eval x (a,j)) = SeedIntervals.count N bin a := by
  classical
  let ks (u : U) (j : Fin k) : Expr σ := .input (p.key u j)
  have atCode (b : A) :
      (∑ u, if wordValue x (ks u) = (code b).val then wordValue x (weight p u) else 0) =
        SeedIntervals.count N bin b := by
    rw [SeedIntervals.count_eq_sum, bucket_eq p N bin slot code x h]
    apply Finset.sum_congr rfl
    intro e _
    cases he : bin e <;> simp [Fin.val_inj, code.injective.eq_iff]
  have hf (t : ℕ) : (∑ u, if wordValue x (ks u) = t then wordValue x (weight p u) else 0) < 2^w := by
    by_cases ht : ∃ b, (code b).val = t
    · obtain ⟨b,rfl⟩ := ht
      exact (atCode b).trans_lt (fits b)
    · rw [bucket_eq p N bin slot code x h]
      have hz (e : N.Edge) : (bin e).any (fun a => decide ((code a).val = t)) = false := by
        cases bin e with
        | none => rfl
        | some a => simp [show (code a).val ≠ t from fun eq => ht ⟨a,eq⟩]
      simp [hz]
  rw [frame, queries_value _ _ _ _ _ hf, fixed_value]
  exact atCode a

/-- One expanded-size bound supplies all required per-bin word capacities. -/
theorem frame_count_of_total (h : Represents p N bin slot code x)
    (fits : (∑ e, N.width e) < 2^w) (a : A) :
    value (fun j => (frame p code).eval x (a,j)) = SeedIntervals.count N bin a := by
  classical
  apply frame_count p N bin slot code x h _ a
  intro b
  rw [SeedIntervals.count_eq_sum]
  apply lt_of_le_of_lt _ fits
  exact Finset.sum_le_sum fun _ _ => by split <;> omega

end Shortening.PublicPopulation

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBandLookup.lean
section

/-! # Computing and scattering the band boundaries to the live cables

Only one copy of the population and pool computations is run. A sorted batch of sparse
queries returns the cut positions from each live cable's own bin, even when the assignment
of cable rows to bins depends on all earlier public profiles.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PoolCircuit

open VPVNP.VerifierNetwork ParseBatchSort Shortening Shortening.SeedIntervals
open scoped Classical

/-- Read every field of a sparse table at the dynamic address of each query. Independent
fields share all gates of the source, including the computation of addresses and payloads. -/
theorem table_reads {A U F σ : Type*} [Fintype A] [Fintype U] [Fintype F] [Fintype σ]
    (k w : ℕ) (code : A ↪ Fin (2^k)) (field : A → F → Fin w → σ) (addr : U → Fin k → σ) :
    let n := Fintype.card A + Fintype.card U
    ∃ f : Frame σ (U × F × Fin w),
      f.size ≤ 1 + Fintype.card F * (2*(n+1)*PublicPopulation.laneCost (Nat.clog 2 n) k w) ∧
      ∀ x u a, value (x ∘ addr u) = (code a).val →
        ∀ f' j, f.eval x (u,f',j) = x (field a f' j) := by
  intro n
  let row (v : F) := PackedLookup.lookup (PackedHistogram.layout A U) code
    (fun a j => .input (field a v j)) (fun u j => .input (addr u j))
  obtain ⟨joint,hj,he⟩ := Crossing.exists_parallelFrames row
  refine ⟨joint.select (fun z => ⟨z.2.1,(z.1,z.2.2)⟩),?_,?_⟩
  · have hpad : 2^(Nat.clog 2 n) ≤ 2*(n+1) := by
      by_cases hz : n = 0
      · simp [hz]
      · exact (PackedHistogram.layout_size A U (Nat.pos_of_ne_zero hz)).le.trans (by dsimp [n]; omega)
    have hr (v : F) : (row v).size ≤ 2*(n+1)*PublicPopulation.laneCost (Nat.clog 2 n) k w := by
      refine (PackedHistogram.queries_size _ _ _ _ 3 (by decide)
        (fun _ _ => by change 1 ≤ 3; decide)
        (fun _ _ => by change 1 ≤ 3; decide)
        (fun _ _ => by change 1 ≤ 3; decide)).trans ?_
      exact Nat.mul_le_mul_right _ hpad
    rw [Frame.select_size]
    apply hj.trans (Nat.add_le_add_left _ 1)
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun v _ => hr v)
  · intro x u a hu v j
    rw [Frame.select_eval,he]
    exact PackedLookup.lookup_bits (PackedHistogram.layout A U) code
      (fun a j => .input (field a v j)) (fun u j => .input (addr u j)) x u a hu j

/-- The combined gate count for compiling bin populations, their pool directories, all
band endpoints and one scatter of those endpoints back to every sparse old row. -/
def scatterCost (A U D C e k w : ℕ) : ℕ :=
  let n := A+U
  let sort := 2*(n+1)*PublicPopulation.laneCost (Nat.clog 2 n) k w
  sort + (2 + A*(C*(w+1)^e)) + 1 + A*(endpointNodes D*(100*(w+1)^2)) +
    (1 + Fintype.card (Band D × Bool) * sort)

/-- A single deterministic Boolean DAG returns the geometric allocator's cut endpoints
at the reserved slot of each charged cable. Both its bin and its pool widths are dynamic. -/
theorem scatter_frames (D m : ℕ) [NeZero D] (hm : 0 < m) :
    ∃ C e : ℕ, ∀ (k w : ℕ) {A : Type} {U σ : Type*} [Fintype A] [Fintype U] [Fintype σ]
      (p : PublicPopulation.Pins U σ k w) (code : A ↪ Fin (2^k)) (perm : Fin D → Equiv.Perm A),
      ∃ f : Frame σ (U × (Band D × Bool) × Fin w),
        f.size ≤ scatterCost (Fintype.card A) (Fintype.card U) D C e k w ∧
        ∀ {P : Type*} {bits : P → ℕ} (N : Crossing.Network D P bits) (bin : N.Edge → Option A)
          (slot : N.Edge ↪ U) (x : σ → Bool),
          PublicPopulation.Represents p N bin slot code x → (∀ a, count N bin a < 2^w) →
          ∀ c a, bin c = some a → ∀ b r, value (fun j => f.eval x (slot c,(b,r),j)) =
            bandEnd (count N bin a) (count N bin a / D) (take N bin perm m a) b r := by
  obtain ⟨C,e,ds⟩ := directory_frames D m hm
  refine ⟨C,e,fun k w A U σ _ _ _ p code perm => ?_⟩
  obtain ⟨dir,hd,ed⟩ := ds w perm
  let pop := PublicPopulation.frame p code
  let directory := dir.subst pop
  obtain ⟨ends,hs,es⟩ := endpoints_frame D w directory
  let retained := Crossing.parallelFrame (Frame.initial (id : σ → σ)) ends
  let pos := fun (a : A) (f : Band D × Bool) (j : Fin w) =>
    (Sum.inr (a,f.1,f.2,j) : σ ⊕ (A × Band D × Bool × Fin w))
  let addr := fun u j => (Sum.inl (p.key u j) : σ ⊕ (A × Band D × Bool × Fin w))
  obtain ⟨reads, hr, er⟩ := table_reads k w code pos addr
  refine ⟨reads.subst retained,?_,?_⟩
  · rw [Frame.subst_size]
    simp only [retained,Crossing.parallelFrame_size,Frame.initial_size,zero_add]
    have hp := PublicPopulation.frame_size p code
    simp only [directory,Frame.subst_size,pop] at hs
    dsimp only [scatterCost]
    dsimp only at hr hp
    rw [Nat.add_comm (Fintype.card U) (Fintype.card A)] at hp
    omega
  · intro P bits N bin slot x hx fit c a hc b r
    have ep := PublicPopulation.frame_count p N bin slot code x hx fit
    have hdir (a : A) (j : LocalWord D) :
        value (fun i => directory.eval x (a,j,i)) = localWord N bin perm m a j := by
      simp only [directory,Frame.subst_eval]
      exact ed N bin (pop.eval x) ep a j
    let fld := fun j : LocalWord D => value (fun i => directory.eval x (a,j,i))
    have hpool : D*fld (.inl 1) ≤ fld (.inl 0) := by
      simpa only [fld,hdir,localWord,Sum.elim_inl,Matrix.cons_val_zero,Matrix.cons_val_one,
        Nat.mul_comm D] using Nat.div_mul_le_self (count N bin a) D
    have htake : ∀ d : Fin D, fld (.inr d) ≤ fld (.inl 1) := by
      intro d
      simpa [fld,hdir,localWord] using take_le N bin perm m a d
    have haddr : value (retained.eval x ∘ addr (slot c)) = (code a).val := by
      have heq : retained.eval x ∘ addr (slot c) = x ∘ p.key (slot c) := by
        funext j
        simp [retained,addr,Function.comp_apply]
      rw [heq]
      exact hx.address c a hc
    have hre : (fun j => (reads.subst retained).eval x (slot c,(b,r),j)) =
        fun j => ends.eval x (a,b,r,j) := by
      funext j
      rw [Frame.subst_eval, er _ _ _ haddr]
      simp [retained,pos]
    rw [hre]
    simpa [hdir,localWord] using es x a hpool htake b r

end Packing.PoolCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInverseSeeds.lean
section

/-! # Public inverse-permutation reads for hook destinations

The pool of direction d in bin a belongs to the seed at the inverse-permuted address. One
fixed table per direction suffices, independently of the actual bins of the live cables.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PoolCircuit

open PackedHistogram VPVNP.VerifierNetwork ParseBatchSort Shortening

/-- Obtain all inverse seed addresses in a single parallel batch of sort-and-scan reads. -/
theorem inverse_seed_frames {A : Type} {U σ : Type*} [Fintype A] [Fintype U] [Fintype σ]
    (D k w : ℕ) (p : PublicPopulation.Pins U σ k w) (code : A ↪ Fin (2^k))
    (name : A → Fin (2^w)) (perm : Fin D → Equiv.Perm A) :
    let n := Fintype.card A + Fintype.card U
    ∃ f : Frame σ (U × Fin D × Fin w),
      f.size ≤ 1 + D * (2*(n+1)*PublicPopulation.laneCost (Nat.clog 2 n) k w) ∧
      ∀ (x : σ → Bool) u a, value (x ∘ p.key u) = (code a).val →
        ∀ d, value (fun j => f.eval x (u,d,j)) = (name ((perm d).symm a)).val := by
  intro n
  let row (d : Fin D) := PackedLookup.lookup (layout A U) code
    (fun a => fixed (name ((perm d).symm a))) (fun u j => .input (p.key u j))
  obtain ⟨g,hg,eg⟩ := Crossing.exists_parallelFrames row
  refine ⟨g.select (fun z => ⟨z.2.1,z.1,z.2.2⟩),?_,?_⟩
  · have pad : 2^(Nat.clog 2 n) ≤ 2*(n+1) := by
      by_cases hz : n = 0
      · simp [hz]
      · exact (layout_size A U (Nat.pos_of_ne_zero hz)).le.trans (by dsimp [n]; omega)
    have hr (d : Fin D) : (row d).size ≤ 2*(n+1)*PublicPopulation.laneCost (Nat.clog 2 n) k w := by
      apply (queries_size _ _ _ _ 3 (by decide)
        (fun _ _ => by change 1 ≤ 3; decide)
        (fun _ _ => by change 1 ≤ 3; decide)
        (fun _ _ => by change 1 ≤ 3; decide)).trans
      exact Nat.mul_le_mul_right _ pad
    rw [Frame.select_size]
    exact hg.trans (Nat.add_le_add_left (by
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun d _ => hr d)) 1)
  · intro x u a hu d
    simp only [Frame.select_eval,eg]
    exact (PackedLookup.lookup_value (layout A U) code (fun a => fixed (name ((perm d).symm a)))
      (fun u j => .input (p.key u j)) x u a hu).trans (fixed_value _ _)

end Packing.PoolCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CoverDeckTranslationKeys.lean
section

/-!
# Translated lookup keys for a digit of a product deck motion

For each candidate translation and residue, modular quaternion multipliers
compute the translated address used by the sparse histogram lookup. The
network uses one multiplication per factor and query row.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open BorderVNP.StackFrame
open VPVNP.VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity.CookLevin

/-- All translated histogram read addresses at one level. Each row is
obtained by left multiplication by its candidate's dynamic translation. -/
theorem translationKeys_frames :
    ∃ C e : ℕ, ∀ q d m : ℕ, ∃ f :
      Frame (Fin m × Fin (keyWidth q d)) (Fin m × (Fin q → Deck d) × Fin (keyWidth q d)),
      f.size ≤ 1 + (m * (Fintype.card (Fin q → Deck d) * q)) * (3 * width d + C * (d+1)^e) ∧
      ∀ (c : Fin m → Fin q → Deck d) j v b,
        f.eval (fun p => keyWord q d (c p.1) p.2) (j,v,b) = keyWord q d (c j * v) b := by
  obtain ⟨C,e,hce⟩ := deckMul_frames
  refine ⟨C,e,?_⟩
  intro q d m
  obtain ⟨mul,hsize,heval⟩ := hce d
  let J := Fin m × (Fin q → Deck d) × Fin q
  let S := Fin m × Fin (keyWidth q d)
  let left (p : J) : Frame S (Slots (width d)) := Frame.initial (fun b => (p.1,keySlots q d (p.2.2,b)))
  let right (p : J) : Frame S (Slots (width d)) :=
    (Frame.initial (Empty.elim : Empty → S)).step fun b => .const (deckWires d (p.2.1 p.2.2) b)
  let single (p : J) := mul.subst (Crossing.parallelFrame (left p) (right p))
  have hs (p : J) : (single p).size ≤ 3*width d + C*(d+1)^e := by
    have hr := Frame.step_size_le (Frame.initial (Empty.elim : Empty → S))
      (fun b : Slots (width d) => .const (deckWires d (p.2.1 p.2.2) b)) 1 (fun _ => le_rfl)
    have hr' : (right p).size ≤ 3*width d := by simpa [right,Slots,mul_comm] using hr
    simpa [single,left] using Nat.add_le_add hr' hsize
  have hev (p : J) (c : Fin m → Fin q → Deck d) :
      (single p).eval (fun z => keyWord q d (c z.1) z.2) =
      deckWires d ((c p.1 * p.2.1) p.2.2) := by
    let x : S → Bool := fun z => keyWord q d (c z.1) z.2
    have hpair : (Crossing.parallelFrame (left p) (right p)).eval x =
        Sum.elim (deckWires d (c p.1 p.2.2)) (deckWires d (p.2.1 p.2.2)) := by
      funext a
      cases a <;> simp [left,right,x,StatementCircuit.Expr.eval]
    funext b
    simpa [single,← show x = (fun z => keyWord q d (c z.1) z.2) from rfl,hpair] using
      congrFun (heval (c p.1 p.2.2) (p.2.1 p.2.2)) b
  obtain ⟨all,ha,hal⟩ := Crossing.exists_parallelFrames (out := fun _ : J => Slots (width d)) single
  let lookup (p : Fin m × (Fin q → Deck d) × Fin (keyWidth q d)) : Σ _ : J, Slots (width d) :=
    let i := (keySlots q d).symm p.2.2
    ⟨(p.1,p.2.1,i.1),i.2⟩
  refine ⟨all.select lookup,?_,?_⟩
  · have h := Finset.sum_le_sum (s := Finset.univ) (fun p _ => hs p)
    simpa [J] using ha.trans (Nat.add_le_add_left h 1)
  · intro c j v b
    simp only [Frame.select_eval,lookup,hal]
    exact congrFun (hev (j,v,((keySlots q d).symm b).1) c) ((keySlots q d).symm b).2

/-- The gate cost of all lookup requests and child outputs, after identifying
the parent once in its table. -/
theorem childRequests_frames :
    ∃ C e : ℕ, ∀ q d : ℕ, ∃ f :
      Frame (Fin (keyWidth q d))
        ((Fin (childCount q d) × Fin (keyWidth q (d+1))) ⊕
        (Fin (childCount q d) × (Fin q → Deck (d+1)) × Fin (keyWidth q (d+1)))),
      f.size ≤ (childrenFrame q d).size + 1 +
        (childCount q d * (Fintype.card (Fin q → Deck (d+1)) * q)) *
          (3 * width (d+1) + C * (d+1+1)^e) ∧
      (∀ u j b, f.eval (keyWord q d u) (.inl (j,b)) = keyWord q (d+1) (childAt q d u j) b) ∧
      ∀ u j v b, f.eval (keyWord q d u) (.inr (j,v,b)) =
        keyWord q (d+1) (childAt q d u j * v) b := by
  obtain ⟨C,e,hce⟩ := translationKeys_frames
  refine ⟨C,e,?_⟩
  intro q d
  obtain ⟨f,hs,h⟩ := hce q (d+1) (childCount q d)
  refine ⟨f.withInput.subst (childrenFrame q d),?_,?_,?_⟩
  · simpa [Nat.add_assoc] using Nat.add_le_add_left hs (childrenFrame q d).size
  · intro u j b
    simp [childrenFrame_eval]
  · intro u j v b
    have hu : (childrenFrame q d).eval (keyWord q d u) =
        (fun p => keyWord q (d+1) (childAt q d u p.1) p.2) :=
      funext fun p => childrenFrame_eval q d u p.1 p.2
    simpa [hu] using h (childAt q d u) j v b

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CoverDeckDigitRead.lean
section

/-! # Reading the selected child of a product-cover residue -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open VPVNP.VerifierNetwork (Frame)

/-- Read the ordinary child address whose flag is set. -/
noncomputable def readFlagged (m k : ℕ) : Frame ((Fin m × Fin k) ⊕ Fin m) (Fin k) :=
  (Frame.initial id).step fun b => PackedChoiceMux.read Sum.inr (fun j => .inl (j,b))

theorem readFlagged_size (m k : ℕ) : (readFlagged m k).size ≤ k*(4*m+1) := by
  unfold readFlagged
  exact (Frame.step_size_le _ _ (4*m+1) (fun _ => PackedChoiceMux.read_size _ _)).trans (by simp)

/-- A one-hot first-minimum flag selects precisely that row's wire value. -/
theorem readFlagged_eval (m k : ℕ) (x : (Fin m × Fin k) ⊕ Fin m → Bool) (j : Fin m)
    (h : ∀ i, x (.inr i) = true ↔ i = j) (b : Fin k) :
    (readFlagged m k).eval x b = x (.inl (j,b)) := by
  have hid : (Frame.initial id).eval x = x := funext (Frame.initial_eval id x)
  simpa [readFlagged,hid] using PackedChoiceMux.read_eval Sum.inr (fun i => Sum.inl (i,b)) x j h

/-- Gate bound for one complete digit, including the translated lookup keys,
two batched histograms per bin, the score comparisons, and the child read. -/
noncomputable def digitCost (B : Type*) [Fintype B] (q d l w U t C e : ℕ) : ℕ :=
  (childrenFrame q d).size + 1 + (childCount q d * (Fintype.card (Fin q → Deck (d+1)) * q)) *
      (3 * width (d+1) + U * (d+1+1)^t) +
    (1 + childCount q d * PackedDeckScore.childCost B (Fin q → Deck l) (Fin q → Deck (d+1))
        (keyWidth q (d+1)) w C e +
      childCount q d * ((15*PackedDeckScore.scoreBits B (Fin q → Deck (d+1)) w+3)*childCount q d+1)) +
    keyWidth q (d+1)*(4*childCount q d+1)

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CoverDeckDigitFrames.lean
section

/-!
# Boolean circuits for a complete conditional deck-digit choice

The only variable inputs are the two physical count arrays and the current
product tile. Relative-bin means cancel in the comparisons, so one circuit
works for all rational centering constants. Its output is the child chosen
by the exact rational routine in the manuscript.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open VPVNP.VerifierNetwork (Frame)

/-- Prior and candidate physical count arrays on the full cover. -/
abbrev CountBits (B : Type*) (q l w : ℕ) := Bool × B × (Fin q → Deck l) × Fin w

/-- A nonnegative bin count represented by ordinary most-significant-first wires. -/
def physicalCount {B : Type*} {q l w : ℕ} (z : CountBits B q l w → Bool)
    (s : Bool) (b : B) (g : Fin q → Deck l) : ℕ :=
  ParseBatchSort.value fun j => z (s,b,g,j)

/-- The complete deterministic digit circuit and its explicit gate bound,
uniform in the number of factors, full depth, digit position and word width. -/
theorem digit_frames :
    ∃ U t C e : ℕ, ∀ (B : Type) [Fintype B] (q d l w : ℕ) (hle : d+1 ≤ l),
      ∃ f : Frame (CountBits B q l w ⊕ Fin (keyWidth q d)) (Fin (keyWidth q (d+1))),
        f.size ≤ digitCost B q d l w U t C e ∧
        ∀ (z : CountBits B q l w → Bool) (u : Fin q → Deck d) (base mean : B → ℚ),
          (∀ s b, (∑ g, physicalCount z s b g) < 2^w) →
          ∃ v, CoverDeck.chooseResidue (CoverDeck.conditionalScore (productReduction q hle)
            (fun b g => (physicalCount z false b g : ℚ) - base b)
            (fun b g => (physicalCount z true b g : ℚ)) mean) (digitChildren q d u) = some v ∧
            f.eval (Sum.elim z (keyWord q d u)) = keyWord q (d+1) v := by
  obtain ⟨U,t,makeRequest⟩ := childRequests_frames
  obtain ⟨C,e,makeChoice⟩ := PackedDeckChoice.exists_choices
  refine ⟨U,t,C,e,?_⟩
  intro B instB q d l w hle
  let m := childCount q d
  let k := keyWidth q (d+1)
  let Raw := CountBits B q l w
  let Parent := Fin (keyWidth q d)
  let Children := Fin m × Fin k
  let Reads := Fin m × (Fin q → Deck (d+1)) × Fin k
  let Src := Raw ⊕ Parent
  let Mid := Src ⊕ (Children ⊕ Reads)
  let π := productReduction q hle
  obtain ⟨req,hr,child,translate⟩ := makeRequest q d
  obtain ⟨decide,hs,choice⟩ := makeChoice B (Fin q → Deck l) (Fin q → Deck (d+1))
    m k w π (productReduction_surjective q hle) (productKey q (d+1))
  let moved : Frame Src (Children ⊕ Reads) := req.subst (Frame.initial Sum.inr)
  let before : Frame Src Mid := moved.withInput
  let inputs : Frame Mid (Raw ⊕ Reads) :=
    Frame.initial (Sum.elim (fun b => .inl (.inl b)) (fun r => .inr (.inr r)))
  let view : Frame Mid (Children ⊕ Fin m) := (decide.subst inputs).withInput.select
    (Sum.elim (fun c => .inl (.inr (.inl c))) Sum.inr)
  let f := (readFlagged m k).subst (view.subst before)
  refine ⟨f,?_,?_⟩
  · have h := Nat.add_le_add (Nat.add_le_add hr hs) (readFlagged_size m k)
    have hb : before.size = req.size := (Frame.withInput_size moved).trans (by simp [moved])
    simpa [f,view,inputs,hb,digitCost,m,k] using h
  · intro z u base mean fits
    let kids := childAt q d u
    let a : Src → Bool := Sum.elim z (keyWord q d u)
    let ch : Children → Bool := fun p => keyWord q (d+1) (kids p.1) p.2
    let read : Reads → Bool := fun p => keyWord q (d+1) (kids p.1 * p.2.1) p.2.2
    let mid : Mid → Bool := Sum.elim a (Sum.elim ch read)
    let x : Raw ⊕ Reads → Bool := Sum.elim z read
    have hparent : (Frame.initial (Sum.inr : Parent → Src)).eval a = keyWord q d u := by
      funext b
      simp [a]
    have hmoved : moved.eval a = req.eval (keyWord q d u) := by
      funext p; simp only [moved,Frame.subst_eval,hparent]
    have hbefore : before.eval a = mid := by
      funext j
      rcases j with j | (j | j)
      · exact Frame.withInput_eval_inl moved a j
      · exact (Frame.withInput_eval_inr moved a (.inl j)).trans
          ((congrFun hmoved (.inl j)).trans (child u j.1 j.2))
      · exact (Frame.withInput_eval_inr moved a (.inr j)).trans
          ((congrFun hmoved (.inr j)).trans (translate u j.1 j.2.1 j.2.2))
    have hx : inputs.eval mid = x := by funext j; cases j <;> simp [inputs,mid,a,x]
    let score := CoverDeck.conditionalScore π
      (fun b g => (physicalCount z false b g : ℚ) - base b)
      (fun b g => (physicalCount z true b g : ℚ)) mean
    have haddr (i : Fin m) (v : Fin q → Deck (d+1)) :
        PackedDeckScore.translated x i v = (productKey q (d+1) (kids i * v)).val := rfl
    have hfit s b v : CoverDeck.histogram π (PackedDeckScore.counts x s b) v < 2^w :=
      (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans_lt (fits s b)
    have hflags (i : Fin m) : decide.eval x i = true ↔
        (List.finRange m).argmin (score ∘ kids) = some i :=
      choice x kids base mean haddr hfit i
    obtain ⟨j,hj⟩ : ∃ j, (List.finRange m).argmin (score ∘ kids) = some j := by
      cases h : (List.finRange m).argmin (score ∘ kids) with
      | some i => exact ⟨i,rfl⟩
      | none =>
        have hl := congrArg List.length (List.argmin_eq_none.mp h)
        have hp := childCount_pos q d
        simp [m] at hl
        omega
    refine ⟨kids j,?_,?_⟩
    · simpa only [kids,childAt_list] using PackedDeckChoice.chosen_child kids score hj
    · have winner (i : Fin m) : view.eval mid (.inr i) = true ↔ i = j := by
        simp only [view,Frame.select_eval,Sum.elim_inr,Frame.withInput_eval_inr,Frame.subst_eval,hx]
        rw [hflags i,hj,Option.some.injEq]
        exact eq_comm
      have selected (b : Fin k) : view.eval mid (.inl (j,b)) = keyWord q (d+1) (kids j) b := by
        simp [view,mid,ch]
      funext b
      simp only [f,Frame.subst_eval]
      change (readFlagged m k).eval ((view.subst before).eval a) b = _
      have hv : (view.subst before).eval a = view.eval mid := by
        funext i; simp [hbefore]
      rw [hv]
      exact (readFlagged_eval m k (view.eval mid) j winner b).trans (selected b)

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CoverDeckDigitCost.lean
section

/-!
# Bit costs of conditional digit selection on the product cover

The sparse key embedding bounds the logarithms in the histogram circuit.
Surjective reduction bounds each intermediate volume by the number of
full-depth product tiles. These two bounds give a single linear volume
factor for the entire search.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open PackedDeckScore

private abbrev Tiles (q l : ℕ) := Fin q → Deck l

private theorem card_mono (q : ℕ) {d l : ℕ} (h : d ≤ l) :
    Fintype.card (Tiles q d) ≤ Fintype.card (Tiles q l) :=
  Fintype.card_le_of_surjective _ (productReduction_surjective q h)

private theorem key_width (q : ℕ) {d l w : ℕ} (h : d ≤ l) :
    keyWidth q d ≤ (90*q)*(l+w+1) := by
  change q*(30*(d+1)*3) ≤ _
  calc
    _ = (90*q)*(d+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

private def widthFactor (b q : ℕ) := 270*q+b+5

private theorem digitWidths (B : Type*) [Fintype B] (q : ℕ) {d l : ℕ} (h : d ≤ l) (w : ℕ) :
    workBits B (Tiles q l) (Tiles q d) (keyWidth q d) w ≤
      widthFactor (Fintype.card B) q * (l+w+1) ∧
    scoreBits B (Tiles q d) w ≤ widthFactor (Fintype.card B) q * (l+w+1) := by
  let b := Fintype.card B
  let K := keyWidth q l
  let S := l+w+1
  have hG : Fintype.card (Tiles q l) ≤ 2^K := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ (productKey q l).injective
  have hH := (card_mono q h).trans hG
  have a : batchBits (Tiles q l) (Tiles q d) ≤ K+1 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_succ]
    omega
  have b' : batchBits (B × Tiles q d) Unit ≤ b+K := by
    apply Nat.clog_le_of_le_pow
    rw [Fintype.card_prod,Fintype.card_unit,pow_add]
    change b * _ + 1 ≤ _
    calc
      _ ≤ b * 2^K + 2^K := Nat.add_le_add (Nat.mul_le_mul_left _ hH) Nat.one_le_two_pow
      _ = (b+1)*2^K := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ b.lt_two_pow_self
  have hl : K ≤ 90*q*S := key_width q (le_refl l)
  have hd : keyWidth q d ≤ 90*q*S := key_width q h
  have h270 : 270*q*S = 3*(90*q*S) := by ring
  have hw : w+1 ≤ S := by dsimp [S]; omega
  have hb : b ≤ b*S := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  change _ ≤ widthFactor b q * S ∧ _ ≤ widthFactor b q * S
  constructor
  · unfold workBits widthFactor
    rw [Nat.add_mul, Nat.add_mul]
    omega
  · have hs : scoreBits B (Tiles q d) w = 2*w+batchBits (B × Tiles q d) Unit := by
      simp [sumBits,batchBits]
    rw [hs]
    unfold widthFactor
    rw [Nat.add_mul, Nat.add_mul]
    omega

private def childFactor (b A C : ℕ) :=
  2 + 1800*b*A^3 + b*C + 2400*(b+2)*A^3

private theorem child_cost_bound (B : Type*) [Fintype B] (q : ℕ) {d l : ℕ} (h : d ≤ l)
    (w C e p : ℕ) (he : e ≤ p) (hp : 3 ≤ p) :
    childCost B (Tiles q l) (Tiles q d) (keyWidth q d) w C e ≤
      Fintype.card (Tiles q l) * childFactor (Fintype.card B) (widthFactor (Fintype.card B) q) C *
        (l+w+1)^p := by
  let V := Fintype.card (Tiles q l)
  let b := Fintype.card B
  let A := widthFactor b q
  let S := l+w+1
  let P := S^p
  have hV : 1 ≤ V := Fintype.card_pos
  have hP : 1 ≤ P := Nat.pow_pos (Nat.succ_pos _)
  have hH : Fintype.card (Tiles q d) ≤ V := card_mono q h
  have hc : Fintype.card (Tiles q l)+Fintype.card (Tiles q d)+1 ≤ 3*V := by
    change V+_+1 ≤ _; omega
  have hb : b*Fintype.card (Tiles q d)+2 ≤ (b+2)*V := by
    rw [add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hH) (by omega)
  have hx : workBits B (Tiles q l) (Tiles q d) (keyWidth q d) w ^3 ≤ A^3*P := by
    apply (Nat.pow_le_pow_left (digitWidths B q h w).1 3).trans
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) hp)
  have hw : (w+1)^e ≤ P :=
    (Nat.pow_le_pow_left (show w+1 ≤ S by dsimp [S]; omega) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) he)
  have hvp : 1 ≤ V*P := Nat.mul_pos hV hP
  apply (childCost_le B (Tiles q l) (Tiles q d) _ w C e).trans
  calc
    _ ≤ 2*(V*P) + 600*b*(3*V)*(A^3*P) + b*V*C*P + 2400*((b+2)*V)*(A^3*P) := by
      change 2 + 600*b*_ * _ + b*_ * C * _ + 2400*(b*_+2)*_ ≤ _
      gcongr
      · omega
    _ = V * childFactor b A C * P := by unfold childFactor; ring

/-- All levels of the tower use a common gate bound linear in the full
product-cover volume and polynomial in the depth and numerical bit width. -/
theorem digitCost_uniform (B : Type*) [Fintype B] (q U t C e : ℕ) :
    ∃ D p : ℕ, ∀ l w d : ℕ, 1 ≤ d → d+1 ≤ l →
      digitCost B q d l w U t C e ≤ Fintype.card (Fin q → Deck l) * D * (l+w+1)^p := by
  let b := Fintype.card B
  let K := 90*q
  let M := 7^(3*q)
  let A := widthFactor b q
  let E := childFactor b A C
  let p := t+e+3
  let D := 3*K+1+5*M*K+1+M*q*(90+U)+(1+M*E+M*((15*A+3)*M+1))+K*(4*M+1)
  refine ⟨D,p,?_⟩
  intro l w d hd hl
  let V := Fintype.card (Tiles q l)
  let S := l+w+1
  let P := S^p
  have hV : 1 ≤ V := Fintype.card_pos
  have hS : 1 ≤ S := Nat.succ_pos _
  have hP : S ≤ P := by
    simpa only [pow_one] using Nat.pow_le_pow_right hS (show 1 ≤ p by dsimp [p]; omega)
  have h1 : 1 ≤ P := hS.trans hP
  have hVP : 1 ≤ V*P := Nat.mul_pos hV h1
  have hPV : P ≤ V*P := Nat.le_mul_of_pos_left _ hV
  have hH : Fintype.card (Tiles q (d+1)) ≤ V := card_mono q hl
  have hF : Fintype.card (Tiles q d) ≤ V := card_mono q (by omega)
  have hM : childCount q d ≤ M := childCount_le q d hd
  have hkd : keyWidth q d ≤ K*P :=
    (key_width q (show d ≤ l by omega)).trans (Nat.mul_le_mul_left _ hP)
  have hk : keyWidth q (d+1) ≤ K*P :=
    (key_width q hl).trans (Nat.mul_le_mul_left _ hP)
  have hku : keyWidth q (d+1) ≤ K*(V*P) := hk.trans (Nat.mul_le_mul_left _ hPV)
  have hW : width (d+1) ≤ 30*P :=
    Nat.mul_le_mul_left _ ((show d+1+1 ≤ S by dsimp [S]; omega).trans hP)
  have ht : (d+1+1)^t ≤ P :=
    (Nat.pow_le_pow_left (show d+1+1 ≤ S by dsimp [S]; omega) _).trans
      (Nat.pow_le_pow_right hS (show t ≤ p by dsimp [p]; omega))
  have hscore : scoreBits B (Tiles q (d+1)) w ≤ A*(V*P) :=
    (digitWidths B q hl w).2.trans (Nat.mul_le_mul_left _ (hP.trans hPV))
  have hchild : childCost B (Tiles q l) (Tiles q (d+1)) (keyWidth q (d+1)) w C e ≤ V*E*P :=
    child_cost_bound B q hl w C e p (by dsimp [p]; omega) (by dsimp [p]; omega)
  have hf : (childrenFrame q d).size ≤ V*(3*(K*P)+P)+(M*(K*P))*(V*4+V) := by
    apply (childrenFrame_size q d).trans
    gcongr
  unfold digitCost
  calc
    _ ≤ (V*(3*(K*P)+P)+(M*(K*P))*(V*4+V)) + (V*P) +
        (M*(V*q))*(3*(30*P)+U*P) +
        (V*P+M*(V*E*P)+M*((15*(A*(V*P))+3*(V*P))*M+(V*P))) +
        (K*(V*P))*(4*M+1) := by
      gcongr
      · omega
    _ = V*D*P := by unfold D; ring

/-- Summing the valid digit budgets through level `l` preserves one volume
factor, with one extra power of the common depth/bit-width bound. -/
theorem digitCost_sum (B : Type*) [Fintype B] (q U t C e : ℕ) :
    ∃ D p : ℕ, ∀ l w : ℕ,
      ∑ d ∈ (Finset.range l).filter (1 ≤ ·), digitCost B q d l w U t C e ≤
        Fintype.card (Fin q → Deck l) * D * (l+w+1)^p := by
  obtain ⟨D,p,h⟩ := digitCost_uniform B q U t C e
  refine ⟨D,p+1,?_⟩
  intro l w
  let budget := Fintype.card (Tiles q l) * D * (l+w+1)^p
  calc
    _ ≤ ∑ _d ∈ (Finset.range l).filter (1 ≤ ·), budget := by
      apply Finset.sum_le_sum
      intro d hd
      obtain ⟨hdl,hd⟩ := Finset.mem_filter.mp hd
      exact h l w d hd (Finset.mem_range.mp hdl)
    _ ≤ l * budget := by
      simp only [Finset.sum_const,nsmul_eq_mul]
      apply Nat.mul_le_mul_right
      exact (Finset.card_filter_le ..).trans_eq (Finset.card_range _)
    _ ≤ (l+w+1)*budget := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by unfold budget; rw [pow_succ]; ring

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CoverDeckRefinementFrame.lean
section

/-! # A near-linear circuit for the complete deck refinement

Starting from the unique level-one residue, successive digit circuits refine
the chosen product address. Each layer retains direct references to the two
original count arrays. The final address agrees with the deterministic
minimum-score choice and its squared-deviation increment meets the uniform
deck average.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open VPVNP.VerifierNetwork (Frame)

/-- Center the prior histogram by its fixed mean and read the candidate
histogram from its second, uncentered bank. -/
def centeredPrior {B : Type*} {q l w : ℕ} (z : CountBits B q l w → Bool) (base : B → ℚ)
    (b : B) (g : Fin q → Deck l) : ℚ := (physicalCount z false b g : ℚ) - base b

/-- The raw candidate bin counts as exact rationals. -/
def candidateCounts {B : Type*} {q l w : ℕ} (z : CountBits B q l w → Bool)
    (b : B) (g : Fin q → Deck l) : ℚ := physicalCount z true b g

/-- All the refinement steps share a single physical input. The chosen output
is exactly the canonical first-minimizing translation of the full tower. -/
theorem refinement_frames (B : Type) [Fintype B] (q : ℕ) :
    ∃ D p : ℕ, ∀ k w : ℕ,
      ∃ f : Frame (CountBits B q (1+k) w) (Fin (keyWidth q (1+k))),
      f.size ≤ Fintype.card (Fin q → Deck (1+k))*D*(1+k+w+1)^p ∧
      ∀ (z : CountBits B q (1+k) w → Bool) (base mean : B → ℚ),
        (∀ s b, (∑ g, physicalCount z s b g) < 2^w) →
        ∃ v, refineDigits q 1 (1+k) (centeredPrior z base) (candidateCounts z) mean 1 k le_rfl =
          some v ∧ f.eval z = keyWord q (1+k) v := by
  obtain ⟨U,t,C,e,hdigit⟩ := digit_frames
  obtain ⟨D,p,hcost⟩ := digitCost_uniform B q U t C e
  refine ⟨D+keyWidth q 1,p+1,?_⟩
  intro k w
  let l := 1+k
  let V := Fintype.card (Fin q → Deck l)
  let S := l+w+1
  let stepCost := V*D*S^p
  have build (j : ℕ) (hj : 1+j ≤ l) :
      ∃ f : Frame (CountBits B q l w) (Fin (keyWidth q (1+j))),
      f.size ≤ keyWidth q 1+j*stepCost ∧
      ∀ (z : CountBits B q l w → Bool) (base mean : B → ℚ),
        (∀ s b, (∑ g, physicalCount z s b g) < 2^w) →
        ∃ v, refineDigits q 1 l (centeredPrior z base) (candidateCounts z) mean 1 j hj = some v ∧
          f.eval z = keyWord q (1+j) v := by
    induction j with
    | zero =>
      let src := Frame.initial (Empty.elim : Empty → CountBits B q l w)
      let literal (b : Fin (keyWidth q 1)) :
          BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr Empty :=
        .const (keyWord q 1 1 b)
      refine ⟨src.step literal, ?_, ?_⟩
      · simpa [src] using Frame.step_size_le src literal 1 (fun _ => le_rfl)
      · intro z base mean _
        exact ⟨1,rfl,funext fun b => (Frame.step_eval src literal z b).trans rfl⟩
    | succ j ih =>
      obtain ⟨prev,hp,he⟩ := ih (by omega)
      obtain ⟨next,hn,he'⟩ := hdigit B q (1+j) l w hj
      refine ⟨next.subst prev.withInput, ?_, ?_⟩
      · have hnext : next.size ≤ stepCost := hn.trans (hcost l w (1+j) (by omega) hj)
        simpa only [Frame.subst_size,Frame.withInput_size,Nat.succ_mul,Nat.add_assoc] using
          Nat.add_le_add hp hnext
      · intro z base mean fits
        obtain ⟨u,hu,hu'⟩ := he z base mean fits
        obtain ⟨v,hv,hv'⟩ := he' z u base mean fits
        have hread : prev.withInput.eval z = Sum.elim z (keyWord q (1+j) u) := by
          funext i
          cases i <;> simp [hu']
        refine ⟨v, ?_, ?_⟩
        · rw [refineDigits,hu,Option.bind_some]
          exact hv
        · funext b
          rw [Frame.subst_eval,hread]
          exact congrFun hv' b
  obtain ⟨f,hf,he⟩ := build k le_rfl
  refine ⟨f, ?_, he⟩
  have hV : 1 ≤ V := Fintype.card_pos
  have hS : 1 ≤ S := Nat.succ_pos _
  have hk : k ≤ S := by dsimp [S,l]; omega
  have hroot : keyWidth q 1 ≤ V*(keyWidth q 1)*S^(p+1) :=
    (Nat.le_mul_of_pos_left _ hV).trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hS))
  calc
    f.size ≤ keyWidth q 1 + k*stepCost := hf
    _ ≤ V*(keyWidth q 1)*S^(p+1) + S*stepCost :=
      Nat.add_le_add hroot (Nat.mul_le_mul_right stepCost hk)
    _ = V*(D+keyWidth q 1)*S^(p+1) := by dsimp only [stepCost]; rw [pow_succ]; ring

/-- A circuit whose size is linear in the volume up to a polynomial in depth
and word length outputs a translation meeting the unconditional squared-
deviation bound for the actual input counts, including arbitrary rational
centering constants. -/
theorem translationChoice_frames (B : Type) [Fintype B] (q : ℕ) :
    ∃ D p : ℕ, ∀ (l w : ℕ), 1 ≤ l →
      ∃ f : Frame (CountBits B q l w) (Fin (keyWidth q l)),
      f.size ≤ Fintype.card (Fin q → Deck l)*D*(l+w+1)^p ∧
      ∀ (z : CountBits B q l w → Bool) (base mean : B → ℚ),
        (∀ s b, (∑ g, physicalCount z s b g) < 2^w) →
        ∃ v : Fin q → Deck l, f.eval z = keyWord q l v ∧
          CoverDeck.increment (centeredPrior z base) (candidateCounts z) mean v ≤
            (∑ h, CoverDeck.increment (centeredPrior z base) (candidateCounts z) mean h) /
              Fintype.card (Fin q → Deck l) := by
  obtain ⟨D,p,make⟩ := refinement_frames B q
  refine ⟨D,p,?_⟩
  intro l w hl
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hl
  obtain ⟨f,hs,he⟩ := make k w
  refine ⟨f,hs,?_⟩
  intro z base mean fits
  obtain ⟨v,hv,hev⟩ := he z base mean fits
  obtain ⟨u,hu,havg⟩ := refineDigits_uniform q k (centeredPrior z base) (candidateCounts z) mean
  rw [hv,Option.some.injEq] at hu
  exact ⟨v,hev,hu.symm ▸ havg⟩

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedDeckWeightedChoice.lean
section

/-!
# Finite motion choice with its actual rational mean

The finite motion candidates are averaged with their rational probabilities
and the subsequent deck translation is uniform. The Boolean frame updates
the running bin means before scoring the candidates. Its output exposes the
updated banks and the ordinal of the first minimizing candidate.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckMean

open PackedDeckCandidate PackedDeckScore
open VPVNP.VerifierNetwork (Frame)

/-- All gates in the mean update and finite-motion choice at one pack. -/
def candidateCost (B G : Type*) [Fintype B] [Fintype G] (m w U t C e M z : ℕ) :=
  (1 + Fintype.card B * meanCost G m w U t) + (1 + m*2*channelCost B G w C e M z +
    m*m*(sumBits B w+1)*(16*(sumBits B w+1)+22) + m*((15*(sumBits B w+1)+3)*m+1))

/-- Positive common-denominator weights specialize the mean updater and
score network to the given distribution. The gate constants are independent
of the finite index types, weights, cover size, and working width. -/
theorem weightedChoice_frames :
    ∃ U t C e M z : ℕ, ∀ (m : ℕ) (prob : Fin m → ℚ) (_ : ∀ c, 0 ≤ prob c) (_ : ∑ c, prob c = 1),
      ∃ P : ℕ, 0 < P ∧ ∀ (B G : Type) [Fintype B] [Fintype G] [Group G] (w : ℕ), P < 2^w →
      ∃ f : Frame (Input B G m w) (Input B G m w ⊕ Fin m),
        f.size ≤ candidateCost B G m w U t C e M z ∧
        (∀ x j, f.eval x (.inl (.inl j)) = x (.inl j)) ∧
        ∀ (x : Input B G m w → Bool) (base : B → ℚ) (K A : ℕ),
          (∀ b, ((P * Fintype.card G : ℕ) : ℚ) * base b = meanNumerator x b) →
          (∀ b, meanNumerator x b ≤ A) →
          (∀ s b g, inputCounts x s b g ≤ K) →
          choiceBits (Fintype.card G) (P * Fintype.card G) K (A+P*(Fintype.card G*K)) ≤ w →
          let μ := fun b => mean prob (fun c => inputCounts x (some c)) b 1
          (∀ b, ((P * Fintype.card G : ℕ) : ℚ) * (base b + μ b) =
            meanNumerator (f.eval x ∘ Sum.inl) b) ∧
          ∀ i, f.eval x (.inr i) = true ↔ (List.finRange m).argmin
            (fun j => uniformScore (inputCounts x none) (inputCounts x (some j)) base μ) = some i := by
  obtain ⟨U,t,makeUpdate⟩ := updateFrames
  obtain ⟨C,e,M,z,makeChoice⟩ := exists_choice
  refine ⟨U,t,C,e,M,z,?_⟩
  intro m prob hn hsum
  obtain ⟨P,pnum,hP,hnum,hprob,hmax⟩ := common_probability_denominator prob hn hsum
  refine ⟨P,hP,?_⟩
  intro B G instB instG groupG w hwidth
  have hw : 0 < w := by cases w with | zero => simp at hwidth; omega | succ _ => omega
  let n := Fintype.card G
  let D := P*n
  have hD : 0 < D := Nat.mul_pos hP Fintype.card_pos
  obtain ⟨upd,hu,bank,hup⟩ := makeUpdate B G m w hw pnum (fun c => (hmax c).trans_lt hwidth)
  obtain ⟨select,hs,hselect⟩ := makeChoice B G m w D hD
  let f := select.withInput.subst upd
  refine ⟨f,by simpa [f,candidateCost] using Nat.add_le_add hu hs,?_,?_⟩
  · intro x j
    simp [f,bank]
  · intro x base K A hbase hold hcount hbits
    let μ := fun b => mean prob (fun c => inputCounts x (some c)) b 1
    let L := A+P*(n*K)
    let y := upd.eval x
    have hcounts (s : Option (Fin m)) : inputCounts y s = inputCounts x s := by
      funext b g
      simp [y,inputCounts,bank]
    have htotal (c : Fin m) (b : B) : ∑ g, inputCounts x (some c) b g ≤ n*K := by
      simpa [n] using Finset.sum_le_sum (s := Finset.univ) (fun g _ => hcount (some c) b g)
    have hnext (b : B) : nextNumerator pnum x b ≤ L := by
      apply Nat.add_le_add (hold b)
      simpa [hnum] using weighted_le pnum (fun c => inputCounts x (some c)) b (fun c => htotal c b)
    have hfit : L < 2^w := (fields_fit n D K L).2.trans_le (Nat.pow_le_pow_right (by decide) hbits)
    have hnum' (b : B) : meanNumerator y b = nextNumerator pnum x b := hup x b ((hnext b).trans_lt hfit)
    have hscale (b : B) : (D : ℚ)*(base b+μ b) = meanNumerator y b := by
      rw [hnum']
      exact scaled_update hP hprob (fun c => inputCounts x (some c)) (meanNumerator x) base hbase b 1
    have hcharge : ∀ i neg b, charge D y i neg b < 2^w :=
      charge_fits D K L y (fun s b g => by rw [hcounts]; exact hcount s b g)
        (fun b => (hnum' b).le.trans (hnext b)) hbits
    have hfirst : f.eval x ∘ Sum.inl = y := by funext i; simp [f,y]
    refine ⟨fun b => by rw [hfirst]; exact hscale b,?_⟩
    intro i
    simpa [f,y,hcounts] using hselect y base μ hscale hcharge i

end PackedDeckMean

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CoverDeckPackBanks.lean
section

/-!
# The two count banks supplied to deck refinement

The prior tile counts pass through on the first channel. A shared one-hot
motion label selects a complete candidate bank for the second channel.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open VPVNP.VerifierNetwork (Frame Expr)
open BinPackingGames.Foundations.Complexity.CookLevin
open PackedDeckCandidate

/-- Count arrays, updated mean numerators, and one-hot finite motion label. -/
abbrev ChoicePins (B : Type*) (q l m w : ℕ) := Input B (Fin q → Deck l) m w ⊕ Fin m

private def bankExpr (B : Type*) (q l m w : ℕ) (p : CountBits B q l w) : Expr (ChoicePins B q l m w) :=
  if p.1 then PackedChoiceMux.read Sum.inr (fun j => .inl (.inl (some j,p.2))) else .input (.inl (.inl (none,p.2)))

/-- Realize the choice of a complete candidate array in parallel, one
short multiplexer per selected output bit. -/
noncomputable def packBanks (B : Type*) [Fintype B] (q l m w : ℕ) :
    Frame (ChoicePins B q l m w) (CountBits B q l w) := (Frame.initial id).step (bankExpr B q l m w)

theorem packBanks_size (B : Type*) [Fintype B] (q l m w : ℕ) :
    (packBanks B q l m w).size ≤ Fintype.card (CountBits B q l w)*(4*m+1) := by
  apply (Frame.step_size_le _ _ (4*m+1) ?_).trans_eq (Nat.zero_add _)
  intro p
  unfold bankExpr
  split
  · exact PackedChoiceMux.read_size _ _
  · change 1 ≤ 4*m+1
    omega

/-- The two physical count words exposed by the selected motion. -/
def bankWord {B : Type*} {q l m w : ℕ} (x : Input B (Fin q → Deck l) m w → Bool)
    (j : Fin m) (p : CountBits B q l w) := x (.inl (if p.1 then some j else none,p.2))

theorem packBanks_eval {B : Type*} [Fintype B] {q l m w : ℕ} (y : ChoicePins B q l m w → Bool)
    (x : Input B (Fin q → Deck l) m w → Bool) (j : Fin m)
    (hraw : ∀ p, y (.inl (.inl p)) = x (.inl p)) (hflag : ∀ i, y (.inr i) = true ↔ i=j) :
    (packBanks B q l m w).eval y = bankWord x j := by
  have hid : (Frame.initial id).eval y = y := funext (Frame.initial_eval id y)
  funext p
  rcases p with ⟨s,tail⟩
  cases s <;> simp [packBanks,bankExpr,bankWord,hid,StatementCircuit.Expr.eval,
    PackedChoiceMux.read_eval _ _ y j hflag,hraw]

@[simp] theorem physicalCount_bankWord {B : Type*} {q l m w : ℕ}
    (x : Input B (Fin q → Deck l) m w → Bool) (j : Fin m) (s : Bool) (b : B) (g : Fin q → Deck l) :
    physicalCount (bankWord x j) s b g = inputCounts x (if s then some j else none) b g := rfl

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CoverDeckPackSelection.lean
section

/-! # One circuit selects the finite pack motion and its deck translation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open PackedDeckCandidate
open VPVNP.VerifierNetwork (Frame)

/-- The selected motion, its two count banks, and the pullback tile address. -/
abbrev SelectionPins (B : Type*) (q l m w : ℕ) :=
  (ChoicePins B q l m w ⊕ CountBits B q l w) ⊕ Fin (keyWidth q l)

/-- Natural range and mean-bank invariants of the physical input at one pack. -/
structure PackInputFits {B : Type*} (q l m w P K A : ℕ)
    (x : Input B (Fin q → Deck l) m w → Bool) (base : B → ℚ) : Prop where
  /-- The previous accumulator is the cleared numerator of the previous means. -/
  mean : ∀ b, ((P * Fintype.card (Fin q → Deck l) : ℕ) : ℚ)*base b = meanNumerator x b
  /-- Bound on the stored previous numerator. -/
  old : ∀ b, meanNumerator x b ≤ A
  /-- Bounds on physical counts, including the prior bank. -/
  counts : ∀ s b g, inputCounts x s b g ≤ K
  /-- A common bit width for counts and all scalar charge comparisons. -/
  width : let n := Fintype.card (Fin q → Deck l)
    choiceBits n (P*n) K (A+P*(n*K)) ≤ w

/-- Uniform source mean at one tile, independent of the tile by deck averaging. -/
noncomputable def packMean {B : Type*} {q l m w : ℕ} (prob : Fin m → ℚ)
    (x : Input B (Fin q → Deck l) m w → Bool) (b : B) : ℚ :=
  PackedDeckMean.mean prob (fun c => inputCounts x (some c)) b 1

/-- Meaning of every output port, and the conditional-expectation guarantee
of the combined finite-motion and deck choice. -/
structure PackSelected {B : Type*} [Fintype B] {q l m w : ℕ} (P : ℕ) (prob : Fin m → ℚ)
    (x : Input B (Fin q → Deck l) m w → Bool) (base : B → ℚ)
    (y : SelectionPins B q l m w → Bool) (j : Fin m) (h : Fin q → Deck l) : Prop where
  /-- The first minimizing finite motion is the unique flagged ordinal. -/
  flags : ∀ i, y (.inl (.inl (.inr i))) = true ↔ i = j
  /-- Every unselected count bank remains available to subsequent geometric reads. -/
  original : ∀ p, y (.inl (.inl (.inl (.inl p)))) = x (.inl p)
  /-- Both banks of the selected comparison, in the order expected by deck arithmetic. -/
  banks : ∀ p, y (.inl (.inr p)) = bankWord x j p
  /-- The pullback translation for counts; the physical posttranslation is its inverse. -/
  key : ∀ b, y (.inr b) = keyWord q l h b
  /-- The new accumulated bin means, with the same fixed probability denominator. -/
  updated : ∀ b, ((P * Fintype.card (Fin q → Deck l) : ℕ) : ℚ) * (base b + packMean prob x b) =
    meanNumerator (fun a => y (.inl (.inl (.inl a)))) b
  /-- The actual full choice costs no more than the average over both random choices. -/
  increment_le : CoverDeck.increment (centeredPrior (bankWord x j) base)
    (candidateCounts (bankWord x j)) (packMean prob x) h ≤
    ∑ i, prob i * uniformScore (inputCounts x none) (inputCounts x (some i)) base (packMean prob x)

private theorem first_minimum {m : ℕ} (prob score : Fin m → ℚ) (hn : ∀ i, 0 ≤ prob i)
    (hs : ∑ i, prob i = 1) :
    ∃ j, (List.finRange m).argmin score = some j ∧ score j ≤ ∑ i, prob i * score i := by
  have hm : 0 < m := by
    by_contra! hz
    have he : m = 0 := by omega
    subst m
    simp at hs
  cases he : (List.finRange m).argmin score with
  | none =>
    have hlen := congrArg List.length (List.argmin_eq_none.mp he)
    simp at hlen
    omega
  | some j =>
    refine ⟨j,rfl,?_⟩
    calc
      score j = ∑ i, prob i * score j := by rw [← Finset.sum_mul,hs,one_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (List.le_of_mem_argmin (List.mem_finRange i) he) (hn i)

/-- One shared circuit for the exact two-part choice. The finite probability
denominator is selected before the cover level. -/
theorem packSelection_frames (B : Type) [Fintype B] (q m : ℕ) (prob : Fin m → ℚ)
    (hn : ∀ i, 0 ≤ prob i) (hsum : ∑ i, prob i = 1) :
    ∃ P U t C e M z D p : ℕ, 0 < P ∧ ∀ (l w : ℕ), 1 ≤ l → P < 2^w →
      ∃ f : Frame (Input B (Fin q → Deck l) m w) (SelectionPins B q l m w),
        f.size ≤ PackedDeckMean.candidateCost B (Fin q → Deck l) m w U t C e M z +
          Fintype.card (CountBits B q l w)*(4*m+1) + Fintype.card (Fin q → Deck l)*D*(l+w+1)^p ∧
        ∀ x base K A, PackInputFits q l m w P K A x base →
          ∃ j h, PackSelected P prob x base (f.eval x) j h := by
  obtain ⟨U,t,C,e,M,z,hfinite⟩ := PackedDeckMean.weightedChoice_frames
  obtain ⟨P,hP,makeFinite⟩ := hfinite m prob hn hsum
  obtain ⟨D,p,makeDeck⟩ := translationChoice_frames B q
  refine ⟨P,U,t,C,e,M,z,D,p,hP,?_⟩
  intro l w hl hw
  obtain ⟨win,hsize,horig,hwin⟩ := makeFinite B (Fin q → Deck l) w hw
  obtain ⟨deck,hdeck,choose⟩ := makeDeck l w hl
  let staged := (packBanks B q l m w).withInput.subst win
  let next := (deck.subst (Frame.initial (Sum.inr : CountBits B q l w → ChoicePins B q l m w ⊕ _))).withInput
  let f := next.subst staged
  refine ⟨f,?_,?_⟩
  · simpa [f,next,staged] using Nat.add_le_add (Nat.add_le_add hsize (packBanks_size B q l m w)) hdeck
  · intro x base K A hx
    obtain ⟨hmean,hflag⟩ := hwin x base K A hx.mean hx.old hx.counts hx.width
    let score i := uniformScore (inputCounts x none) (inputCounts x (some i)) base (packMean prob x)
    obtain ⟨j,hj,havg⟩ := first_minimum prob score hn hsum
    have flags (i : Fin m) : win.eval x (.inr i) = true ↔ i=j := by
      rw [hflag]
      change (List.finRange m).argmin score = some i ↔ _
      rw [hj,Option.some.injEq]
      exact eq_comm
    have hb := packBanks_eval (win.eval x) x j (horig x) flags
    have hmid : staged.eval x = Sum.elim (win.eval x) (bankWord x j) := by
      funext a
      cases a <;> simp [staged,hb]
    let n := Fintype.card (Fin q → Deck l)
    let L := A+P*(n*K)
    have hL : L < 2^w := (fields_fit n (P*n) K L).2.trans_le (Nat.pow_le_pow_right (by decide) hx.width)
    have hcap : n*K < 2^w := lt_of_le_of_lt (by
      have hmult := Nat.mul_le_mul_right (n*K) (show 1 ≤ P from hP)
      dsimp [L]
      simpa only [one_mul] using hmult.trans (Nat.le_add_left _ A)) hL
    have hfits (s : Bool) (b : B) : (∑ g, physicalCount (bankWord x j) s b g) < 2^w := by
      have h := Finset.sum_le_sum (s := Finset.univ) (fun g _ => hx.counts (if s then some j else none) b g)
      exact (by simpa [n] using h : (∑ g, physicalCount (bankWord x j) s b g) ≤ n*K).trans_lt hcap
    obtain ⟨h,hkey,hbound⟩ := choose (bankWord x j) base (packMean prob x) hfits
    have hroute : (Frame.initial (Sum.inr : CountBits B q l w → ChoicePins B q l m w ⊕ _)).eval
        (staged.eval x) = bankWord x j := by funext a; simp [hmid]
    have first (a : ChoicePins B q l m w) : f.eval x (.inl (.inl a)) = win.eval x a := by
      simp [f,next,hmid]
    refine ⟨j,h,⟨fun i => by rw [first]; exact flags i,
      fun p => by rw [first]; exact horig x p, fun a => by simp [f,next,hmid],
      fun b => by simp [f,next,hroute,hkey],?_,?_⟩⟩
    · intro b
      have hbank : (fun a => f.eval x (.inl (.inl (.inl a)))) = win.eval x ∘ Sum.inl :=
        funext fun a => first (.inl a)
      rw [hbank]
      exact hmean b
    · apply hbound.trans
      change score j ≤ ∑ i, prob i * score i
      exact havg

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CoverDeckPackCost.lean
section

/-!
# Linear-volume cost of the finite pack choice

The high cover contributes one lane per actual product tile. Only its binary
key width enters the polynomial factors in the sorting and scoring costs.
The number of candidates and the number of relative bins are fixed.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open RationalHitting PackedDeckScore

private theorem log_lanes (m q l : ℕ) :
    Nat.clog 2 (m*Fintype.card (Fin q → Deck l)+2) ≤ m+2+keyWidth q l := by
  have h : Fintype.card (Fin q → Deck l) ≤ 2^(keyWidth q l) := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ (productKey q l).injective
  apply Nat.clog_le_of_le_pow
  rw [pow_add]
  calc
    _ ≤ m*2^(keyWidth q l)+2*2^(keyWidth q l) := Nat.add_le_add (Nat.mul_le_mul_left m h)
      (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    _ = (m+2)*2^(keyWidth q l) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (m+2).lt_two_pow_self.le

private def keyBound (q : ℕ) : TimeBound := .const (90*q) * TimeBound.variable

private theorem key_le (q l w : ℕ) : keyWidth q l ≤ (keyBound q).eval (l+w+1) := by
  change q*(30*(l+1)*3) ≤ 90*q*(l+w+1)
  calc
    _ = 90*q*(l+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

private def channelBound (B : Type*) [Fintype B] (q C e M z : ℕ) : TimeBound :=
  let X := TimeBound.variable
  let L := .const (batchBits B Unit) + (keyBound q+3) + X + 1
  let b := Fintype.card B
  1 + .const b * (2 + 7200*3*L^3 + .const C*X^e + 9*(.const M*X^z+X*(16*X+22)+1)) +
    2400 * .const (b+2) * L^3

private theorem channel_le (B : Type*) [Fintype B] (q l w C e M z : ℕ) :
    PackedDeckCandidate.channelCost B (Fin q → Deck l) w C e M z ≤
      Fintype.card (Fin q → Deck l) * (channelBound B q C e M z).eval (l+w+1) := by
  let G := Fin q → Deck l
  let V := Fintype.card G
  let b := Fintype.card B
  let S := l+w+1
  let L := batchBits B Unit + ((keyBound q).eval S+3) + S + 1
  have hv : 1 ≤ V := Fintype.card_pos
  have hw : w+1 ≤ S := by dsimp [S]; omega
  have hw' : w ≤ S := by omega
  have hkey := key_le q l w
  have hlog := log_lanes 1 q l
  have hg : batchBits G Unit ≤ (keyBound q).eval S+3 := by
    change Nat.clog 2 (V+1) ≤ _
    have hl : Nat.clog 2 (V+1) ≤ Nat.clog 2 (V+2) := Nat.clog_mono_right _ (by omega)
    simp only [one_mul] at hlog
    dsimp [S,V,G] at *; omega
  have hL : PackedDeckCandidate.workBits B G w ≤ L := by
    dsimp only [PackedDeckCandidate.workBits,L]; omega
  have hcount : V+2 ≤ 3*V := by omega
  have hscalar : 9*(M*(w+1)^z+w*(16*w+22)+1) ≤ V*(9*(M*S^z+S*(16*S+22)+1)) :=
    (show _ ≤ 9*(M*S^z+S*(16*S+22)+1) by gcongr).trans (Nat.le_mul_of_pos_left _ hv)
  have hsum : 2400*(b+2)*PackedDeckCandidate.workBits B G w^3 ≤ V*(2400*(b+2)*L^3) :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL 3)).trans (Nat.le_mul_of_pos_left _ hv)
  apply (PackedDeckCandidate.channelCost_le B G w C e M z).trans
  calc
    _ ≤ V + b*(2*V+7200*(3*V)*L^3+V*(C*S^e)+V*(9*(M*S^z+S*(16*S+22)+1))) +
        V*(2400*(b+2)*L^3) := by
      change 1+b*(2+7200*(V+2)*_+V*(C*(w+1)^e)+9*(M*(w+1)^z+w*(16*w+22)+1))+
        2400*(b+2)*_ ≤ _
      gcongr
      omega
    _ = V*(channelBound B q C e M z).eval S := by
      simp only [channelBound,L,b,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_pow,
        TimeBound.eval_const,TimeBound.eval_numeral,TimeBound.eval_variable]; ring

private def meanBound (m q U t : ℕ) : TimeBound :=
  let X := TimeBound.variable
  let A := .const (m+2) + keyBound q + X + 1
  .const (m+1)*(2*X) + (1 + .const (m+1)*(.const U*X^t) + 2400*.const (m+2)*A^3)

private theorem mean_le (m q l w U t : ℕ) :
    PackedDeckMean.meanCost (Fin q → Deck l) m w U t ≤
      Fintype.card (Fin q → Deck l) * (meanBound m q U t).eval (l+w+1) := by
  let V := Fintype.card (Fin q → Deck l)
  let S := l+w+1
  let A := m+2 + (keyBound q).eval S + S + 1
  have hV : 1 ≤ V := Fintype.card_pos
  have hW : w+1 ≤ S := by dsimp [S]; omega
  have hw : w ≤ S := by omega
  have hn : m*V+1 ≤ (m+1)*V := by rw [add_mul,one_mul]; omega
  have hn' : m*V+1+1 ≤ (m+2)*V := by rw [add_mul]; omega
  have hb : Nat.clog 2 (m*V+1+1)+w+1 ≤ A := by
    change Nat.clog 2 (m*V+2)+w+1 ≤ A
    have h := log_lanes m q l
    have hk := key_le q l w
    dsimp only [A,S,V] at *; omega
  apply (PackedDeckMean.meanCost_le (Fin q → Deck l) m w U t).trans
  calc
    _ ≤ ((m+1)*V)*(2*S) + (V+((m+1)*V)*(U*S^t)+2400*((m+2)*V)*A^3) := by
      change (m*V+1)*(2*w)+(1+(m*V+1)*(U*(w+1)^t)+2400*(m*V+1+1)*_ ) ≤ _
      gcongr
    _ = V*(meanBound m q U t).eval S := by
      simp only [meanBound,A,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_pow,
        TimeBound.eval_numeral,TimeBound.eval_const,TimeBound.eval_variable]; ring

/-- The motion scoring, mean update, and two selected count banks together
cost one factor of actual product-tile volume times a polynomial in the sum
of the cover depth and count width. The polynomial is common to every pack. -/
theorem packCost_uniform (B : Type*) [Fintype B] (q m U t C e M z : ℕ) :
    ∃ D p : ℕ, ∀ l w : ℕ,
      PackedDeckMean.candidateCost B (Fin q → Deck l) m w U t C e M z +
        Fintype.card (CountBits B q l w)*(4*m+1) ≤
          Fintype.card (Fin q → Deck l)*D*(l+w+1)^p := by
  let b := Fintype.card B
  let X := TimeBound.variable
  let A : TimeBound := X + .const (Nat.clog 2 (b+1)) + 1
  let choice : TimeBound := .const (m*m)*A*(16*A+22) + .const m*((15*A+3)*.const m+1)
  let budget := (1 + .const b * meanBound m q U t) +
    (1 + .const (m*2)*channelBound B q C e M z + choice) + .const (2*b)*X*.const (4*m+1)
  obtain ⟨D,p,_,_,hg⟩ := budget.growth
  refine ⟨D,p,?_⟩
  intro l w
  let G := Fin q → Deck l
  let V := Fintype.card G
  let S := l+w+1
  have hV : 1 ≤ V := Fintype.card_pos
  have hw : w ≤ S := by dsimp [S]; omega
  have ha : sumBits B w + 1 ≤ A.eval S := by
    change w + Nat.clog 2 (b+1) + 1 ≤ S + Nat.clog 2 (b+1) + 1; omega
  have hsel : m*m*(sumBits B w+1)*(16*(sumBits B w+1)+22) +
        m*((15*(sumBits B w+1)+3)*m+1) ≤ V*choice.eval S := by
    apply (Nat.le_mul_of_pos_left _ hV).trans'
    change _ ≤ m*m*A.eval S*(16*A.eval S+22)+m*((15*A.eval S+3)*m+1)
    gcongr
  have hcard : Fintype.card (CountBits B q l w) = 2*b*V*w := by
    simp only [CountBits,b,V,G,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]; ring
  have hm := mean_le m q l w U t
  have hc := channel_le B q l w C e M z
  calc
    _ ≤ (V+b*(V*(meanBound m q U t).eval S)) +
        (V + m*2*(V*(channelBound B q C e M z).eval S) + V*choice.eval S) +
        2*b*V*S*(4*m+1) := by
      rw [hcard]
      unfold PackedDeckMean.candidateCost
      rw [Nat.add_assoc (1+m*2*_) (m*m*_ *_) (m*_)]
      gcongr
    _ = V*budget.eval S := by
      simp only [budget,X,TimeBound.eval_mul,TimeBound.eval_add,TimeBound.eval_const,
        TimeBound.eval_variable,TimeBound.eval_numeral]; ring
    _ ≤ _ := by
      simpa only [mul_assoc] using Nat.mul_le_mul_left V (hg S (by dsimp [S]; omega))

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenPublicEndpointIndex.lean
section

/-! # Fixed pin order for the three old-band rectangles and the paid seed bank -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicEndpoints.Successor

open Crossing SeedIntervals StaticRows

/-- All band codes occur in the rectangle, including the tail at code zero. -/
noncomputable def bandEquiv (D : ℕ) : Band D ≃ Fin (2*D+1) :=
  Equiv.ofBijective (bandRow D) <| (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨(bandRow D).injective, by simp [Band,Nat.mul_comm,Nat.add_comm]⟩

private def oldRect (n D : ℕ) : Serializer.Row n D ≃ (Fin 3 × (Fin n × Band D)) where
  toFun r := (r.2.2,r.1,r.2.1)
  invFun r := (r.2.1,r.2.2,r.1)
  left_inv _ := rfl
  right_inv _ := rfl

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {A : Type} [Fintype A] {nSeeds : ℕ}

/-- The cable pin permutation is fixed by the rectangle capacities and the seed numbering.
It is independent of the old occupancy, the current geometry, and the histogram branch. -/
noncomputable def candidateEquiv (n : ℕ) (seed : A ≃ Fin nSeeds) :
    Serializer.Row n D ⊕ (A × TemplateEdge e) ≃ Fin (edgeCapacity e n nSeeds) :=
  let old := (oldRect n D).trans (((Equiv.refl (Fin 3)).prodCongr
    (((Equiv.refl (Fin n)).prodCongr (bandEquiv D)).trans finProdFinEquiv)).trans finProdFinEquiv)
  let bank := (seed.prodCongr (Fintype.equivFin (TemplateEdge e))).trans finProdFinEquiv
  ((old.sumCongr bank).trans finSumFinEquiv).trans (finCongr (by unfold edgeCapacity; ring))

omit [Fintype A] in
/-- Every old-band input pin is the corresponding static candidate, including its holes. -/
theorem candidateEquiv_old (n : ℕ) (seed : A ≃ Fin nSeeds) (r : Serializer.Row n D) :
    candidateEquiv e n seed (.inl r) = bandCandidate e nSeeds r.2.2 r.1 r.2.1 := by
  apply Fin.ext
  rw [bandCandidate_val]
  change (bandRow D r.2.1).val + (2*D+1)*r.1.val + (n*(2*D+1))*r.2.2.val = _
  ring

variable [NeZero D] {P : Type*} {bits : P → ℕ} (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)

/-- Every paid-bank input pin occupies the corresponding physical cable row. -/
theorem candidateEquiv_bank {n : ℕ} (old : p.layout.Edge ↪ Fin n) (seed : A ≃ Fin nSeeds)
    (a : A) (u : TemplateEdge e) :
    candidateEquiv e n seed (.inr (a,u)) = edgeRows e p bin perm old seed.toEmbedding (.inr (.inr ⟨a,u⟩)) := by
  apply Fin.ext
  rw [bankRow]
  change 3*(n*(2*D+1)) + ((Fintype.equivFin (TemplateEdge e) u).val + Fintype.card (TemplateEdge e)*(seed a).val) = _
  simp only [Equiv.toEmbedding_apply]
  ring

end Shortening.PublicEndpoints.Successor

end BorderVNP
end Computability
end OAI

end
