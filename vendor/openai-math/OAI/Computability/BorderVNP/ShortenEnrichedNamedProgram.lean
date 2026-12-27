-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.ShortenPublicDenseOperands
import OAI.Computability.BorderVNP.ShortenPublicEndpoint
import OAI.Computability.BorderVNP.DiagonalTaggedHistoryCatalog
import OAI.Computability.BorderVNP.PackedSelectedRecordRanges

-- OAI/Computability/BorderVNP/ShortenPublicSelectedOperands.lean
section

/-! # Physical old-cable operands of the same selected geometric successor -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicDenseReceipt

open Cover Cover.Frame Cover.AddressCircuit Hecke Crossing Epoch Catalog StaticRows CombiningStep
open PreparedBins Framed PublicSegments PublicRelative PublicPopulation PublicParallel
open Packing DirectoryCircuit PublicDirectory BankCircuit VPVNP.VerifierNetwork ParseBatchSort
open BorderVNP.PackedHistoryCircuit.Normalized
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m}
    {S : Finset (HyperbolicHost (Cube D))} {h H ν : ℝ} (src : SourceTemplate e h H ν S)

/-- The common stage is chosen using only the physical child tables. It
works for every word tuple on those same tables. -/
def OperandNodeReads {lev d copies V E seeds w : ℕ} {Data P : Type} [Fintype Data] {bits : P → ℕ}
    (O : Operands (Fin copies × (Fin E ⊕ Raw Data V E w w)) (Seed src.bins lev) D (copies*E) w)
    (level : lev+1=d+2*src.word) (hk : 0<copies)
    (seed : ((Cube D → Deck (d+2*src.word)) × src.bins.Bin) ≃ Fin seeds)
    (child : Fin copies → PlacedPack D P bits K (Cube D) (lev+2*src.word))
    (site : ∀ i, (child i).pack.layout.Site ↪ Fin V) (row : ∀ i, (child i).pack.layout.Edge ↪ Fin E)
    (dummy : ∀ i, Fin E → (child i).pack.layout.Site)
    (x : Fin copies × (Fin E ⊕ Raw Data V E w w) → Bool)
    (f : Frame ((Fin copies × (Fin E ⊕ Raw Data V E w w)) ⊕ Words (Seed src.bins lev) e.count w)
      (Result src.bins e d src.word copies V E seeds w)) : Prop :=
  let old := parallelName site
  let slot := parallelName row
  let physSeed := (seedLevel level).trans seed
  let hole := nextDummy e (raw child) slot (parallelDummy dummy) physSeed
  ∃ (L : Labels src.bins (fun i => (child i).pack) (fun i => (child i).active) (childSites child))
    (ω : Fin copies → PackSample (lattice 1) elliptic (Cube D) (lev+1) src.word)
    (g : src.bins.DensePlacement child L ω slot m),
    let s := src.bins.densePlacedStep child L ω slot g
    src.bins.SampleDeviation child L ω hk src.motion ∧
    Nonempty (src.bins.DenseReceipt e child L ω slot s hk H ν src.mean src.motion src.record) ∧
    O.OnStage e s old slot physSeed x ∧
    ∀ z : Words (Seed src.bins lev) e.count w → Bool,
      let y := f.eval (Sum.elim x z)
      (y (.inr ()) = true ↔ Accepted e s.matched (fun a t j => z (a,t,j))) ∧
      ∀ hist : s.Index e, (∀ a t, (hist a).val t = value (fun j => z (a,t,j))) →
        (s.directory e old physSeed.toEmbedding hole hist).dense.Reads (src.bins.successorSites src.word e)
          (segmentField (factorEnum D) (src.bins.successorSites src.word e) level) (y ∘ Sum.inl)

omit [NeZero D] [Field K] in
private theorem parallel_width {copies prior W : ℕ} {P : Type} {bits : P → ℕ}
    (child : Fin copies → PlacedPack D P bits K (Cube D) prior) (cap : ∀ i, (∑ c, (child i).pack.layout.width c) ≤ W) :
    (∑ c, (raw child).layout.width c) ≤ copies*W := by
  change (∑ c : Σ i, (child i).pack.layout.Edge, (child c.1).pack.layout.width c.2) ≤ _
  rw [Fintype.sum_sigma]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => cap i)

set_option maxHeartbeats 2100000 in
/-- Compile a complete measured combining node. All constants precede its
level, fan-in, name capacities, port type and count width. The same selected
dense receipt covers every accepted profile from this input. -/
theorem selectedOperands_frames (hm : 0 < m) :
    ∃ P₀ cut : ℕ, ∃ front : FrontCosts, ∃ C p F s : ℕ, 0<P₀ ∧
      ∀ {P : Type} {bits : P → ℕ} (lev d copies : ℕ) (_ : src.floor ≤ lev) (_ : 1 ≤ d)
        (level : lev+1=d+2*src.word) (hk : 0<copies) (_ : cut ≤ lev+1+2*src.word)
        {Data : Type} [Fintype Data] (V E seeds W w : ℕ)
        (field : FieldBit (↥S) (Cube D) (lev+2*src.word+1) → Data)
        (seed : ((Cube D → Deck (d+2*src.word)) × src.bins.Bin) ≃ Fin seeds),
        let vol := Fintype.card (Cube D → Deck (lev+1))
        let q := Fintype.card (Cube D)
        P₀ < 2^w → W < 2^w → packRunWidth vol P₀ copies W ≤ w →
        copies*V ≤ 2^w → seeds ≤ 2^w → siteCapacity e (copies*V) seeds ≤ 2^w → edgeCapacity e (copies*E) seeds ≤ 2^w →
        Nat.clog 2 (widthMultiplier e*(copies*W)+1) ≤ w →
        ∃ O : Operands (Fin copies × (Fin E ⊕ Raw Data V E w w)) (Seed src.bins lev) D (copies*E) w,
        ∃ f : Frame ((Fin copies × (Fin E ⊕ Raw Data V E w w)) ⊕ Words (Seed src.bins lev) e.count w)
          (Result src.bins e d src.word copies V E seeds w),
          O.keyBits = operandBits D src.bins.Bin lev ∧ O.frame.size ≤ f.size ∧
          (∀ T l, copies*E ≤ T → w ≤ Nat.clog 2 (T+1) → d+1 ≤ l →
            Nat.clog 2 (seeds+copies*E)+(Nat.clog 2 (Fintype.card src.bins.Bin)+keyWidth q (d+2*src.word))+w+1 ≤ l →
            w+Nat.clog 2 (e.count+1)+1 ≤ l →
            f.size ≤ front.bound copies V E w (Fintype.card Data) (Fintype.card src.bins.types) q
              (lev+1) src.word vol T +
              ((1+copies*E*(C*(d+1)^p)+copies*E*Nat.clog 2 (Fintype.card src.bins.Bin)*(2*Fintype.card src.bins.Bin+1)+1) +
                seeds*((sitePattern (n := src.word) src.bins).bins+90*q*(d+2*src.word+1)) +
                (copies*V+copies*E+seeds+1)*F*l^s)) ∧
          ∀ (child : Fin copies → PlacedPack D P bits K (Cube D) (lev+2*src.word))
            (site : ∀ i, (child i).pack.layout.Site ↪ Fin V) (row : ∀ i, (child i).pack.layout.Edge ↪ Fin E)
            (dummy : ∀ i, Fin E → (child i).pack.layout.Site)
            (x : Fin copies × (Fin E ⊕ Raw Data V E w w) → Bool),
            (∀ i, Catalog.PlacedAt S h (child i)) →
            (∀ i j, x (i,.inl j) = true ↔ j ∈ Set.range (row i)) →
            (∀ i, SegmentReady S (child i).pack.layout (site i) (row i) (dummy i) (child i).site field
              (child i).charged (fun j => x (i,.inr j))) →
            (∀ i, (∑ c, (child i).pack.layout.width c) ≤ W) →
            OperandNodeReads src O level hk seed child site row dummy x f := by
  obtain ⟨P₀,cut,cost,hP,select⟩ := selectedFront_frames src.bins src.compiled
  obtain ⟨C,p,F,s,build⟩ := backend_table_frames src.bins e hm src.word
  refine ⟨P₀,cut,cost,C,p,F,s,hP,?_⟩
  intro P bits lev d copies hd hr level hk hc Data instData V E seeds W w field seed vol q den fit run fitV hn hs he wfits
  obtain ⟨front,fs,fr⟩ := select lev d copies (src.floor_pos.trans_le hd) hr level hk hc V E W w field den fit run fitV
  obtain ⟨pf,back,pfs,exposes,bs,br⟩ := build (P := P) (bits := bits) d lev copies V E seeds w hr level Data field seed hn hs he
  let O : Operands (Fin copies × (Fin E ⊕ Raw Data V E w w)) (Seed src.bins lev) D (copies*E) w :=
    ⟨NumericTable src.bins Data d src.word copies V E w,inferInstance,numericWidth src.bins d src.word,
      pf.subst front,numericPins src.bins d src.word copies V E w level field,numericColumns src.bins Data d src.word copies V E w,
      numericCode src.bins level,CanonicalPlacement.perm (fun t : src.bins.types => t.val.radius) src.bins.chart⟩
  let node := (back.subst (withWords front)).select Sum.inr
  refine ⟨O,node,?_,?_,?_,?_⟩
  · change numericWidth src.bins d src.word = operandBits D src.bins.Bin lev
    unfold numericWidth operandBits
    rw [level]
  · change (pf.subst front).size ≤ node.size
    simpa only [node,Frame.select_size,Frame.subst_size,withWords_size] using Nat.add_le_add_left pfs front.size
  · intro T l hE hW hD hL hG
    rw [show node.size=front.size+back.size by simp [node,withWords_size]]
    exact Nat.add_le_add (fs T hE hW) (bs l hD hL hG)
  intro child site row dummy x good present ready cap
  obtain ⟨occ,old,cls,L,ω,occTrue,saved,labels,dev,sampled⟩ :=
    fr child site row dummy x present ready (fun i => (good i).short) (fun i => (good i).midpoint) cap
  obtain ⟨stage,⟨receipt⟩⟩ := src.run_selected lev hd hk child good L ω (parallelName row) dev
  let trace := receipt.trace
  have certified (z : Words (Seed src.bins lev) e.count w → Bool) := br child site row dummy occ old cls L ω occTrue saved labels (copies*W) (parallel_width child cap)
    wfits trace.geometry trace.moved trace.chart trace.project z
  refine ⟨L,ω,trace.geometry,dev,⟨trace.realizes ▸ receipt⟩,⟨rfl,nextDummy e (raw child) (parallelName row) (parallelDummy dummy) ((seedLevel level).trans seed),?_⟩,?_⟩
  · have z0 := fun _ : Words (Seed src.bins lev) e.count w => false
    have old := (certified z0).1
    rw [exposes] at old
    change Ready e _ _ _ _ _ _ _ _ _ _ ((pf.subst front).eval x)
    have join : (pf.subst front).eval x = pf.eval (front.eval x) := funext fun j => Frame.subst_eval pf front x j
    rw [join,sampled]
    exact old
  · intro z
    have hx : node.eval (Sum.elim x z) = back.eval (Sum.elim (front.eval x) z) ∘ Sum.inr := by
      funext j
      simp only [node,Frame.select_eval,Frame.subst_eval,withWords_eval,Function.comp_apply]
    rw [hx,sampled]
    exact (certified z).2

end Shortening.PublicDenseReceipt

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenPublicDenseReceipt.lean
section

/-!
# The selected dense receipt and its saved physical successor on one circuit

A fixed Boolean circuit consumes the separate old pack rectangles and the
physical profile count guesses. Its chosen stage is fixed by the old wires
before any guessed count is read. On every accepted count tuple it produces
the full occupied public table of the actual saved dense successor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicDenseReceipt

open Cover Cover.Frame Cover.AddressCircuit Hecke Crossing Epoch Catalog StaticRows CombiningStep
open PreparedBins Framed PublicSegments PublicRelative PublicPopulation PublicParallel
open Packing DirectoryCircuit PublicDirectory BankCircuit VPVNP.VerifierNetwork ParseBatchSort
open BorderVNP.PackedHistoryCircuit.Normalized
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m}
    {S : Finset (HyperbolicHost (Cube D))} {h H ν : ℝ} (src : SourceTemplate e h H ν S)

/-- The common stage is chosen using only the physical child tables. It
works for every word tuple on those same tables. -/
def NodeReads {lev d copies V E seeds w : ℕ} {Data P : Type} [Fintype Data] {bits : P → ℕ}
    (level : lev+1=d+2*src.word) (hk : 0<copies)
    (seed : ((Cube D → Deck (d+2*src.word)) × src.bins.Bin) ≃ Fin seeds)
    (child : Fin copies → PlacedPack D P bits K (Cube D) (lev+2*src.word))
    (site : ∀ i, (child i).pack.layout.Site ↪ Fin V) (row : ∀ i, (child i).pack.layout.Edge ↪ Fin E)
    (dummy : ∀ i, Fin E → (child i).pack.layout.Site)
    (x : Fin copies × (Fin E ⊕ Raw Data V E w w) → Bool)
    (f : Frame ((Fin copies × (Fin E ⊕ Raw Data V E w w)) ⊕ Words (Seed src.bins lev) e.count w)
      (Result src.bins e d src.word copies V E seeds w)) : Prop :=
  let old := parallelName site
  let slot := parallelName row
  let physSeed := (seedLevel level).trans seed
  let hole := nextDummy e (raw child) slot (parallelDummy dummy) physSeed
  ∃ (L : Labels src.bins (fun i => (child i).pack) (fun i => (child i).active) (childSites child))
    (ω : Fin copies → PackSample (lattice 1) elliptic (Cube D) (lev+1) src.word)
    (g : src.bins.DensePlacement child L ω slot m),
    let s := src.bins.densePlacedStep child L ω slot g
    src.bins.SampleDeviation child L ω hk src.motion ∧
    Nonempty (src.bins.DenseReceipt e child L ω slot s hk H ν src.mean src.motion src.record) ∧
    ∀ z : Words (Seed src.bins lev) e.count w → Bool,
      let y := f.eval (Sum.elim x z)
      (y (.inr ()) = true ↔ Accepted e s.matched (fun a t j => z (a,t,j))) ∧
      ∀ hist : s.Index e, (∀ a t, (hist a).val t = value (fun j => z (a,t,j))) →
        (s.directory e old physSeed.toEmbedding hole hist).dense.Reads (src.bins.successorSites src.word e)
          (segmentField (factorEnum D) (src.bins.successorSites src.word e) level) (y ∘ Sum.inl)

set_option maxHeartbeats 2100000 in
/-- Compile a complete measured combining node. All constants precede its
level, fan-in, name capacities, port type and count width. The same selected
dense receipt covers every accepted profile from this input. -/
theorem selectedReceipt_frames (hm : 0 < m) :
    ∃ P₀ cut : ℕ, ∃ front : FrontCosts, ∃ C p F s : ℕ, 0<P₀ ∧
      ∀ {P : Type} {bits : P → ℕ} (lev d copies : ℕ) (_ : src.floor ≤ lev) (_ : 1 ≤ d)
        (level : lev+1=d+2*src.word) (hk : 0<copies) (_ : cut ≤ lev+1+2*src.word)
        {Data : Type} [Fintype Data] (V E seeds W w : ℕ)
        (field : FieldBit (↥S) (Cube D) (lev+2*src.word+1) → Data)
        (seed : ((Cube D → Deck (d+2*src.word)) × src.bins.Bin) ≃ Fin seeds),
        let vol := Fintype.card (Cube D → Deck (lev+1))
        let q := Fintype.card (Cube D)
        P₀ < 2^w → W < 2^w → packRunWidth vol P₀ copies W ≤ w →
        copies*V ≤ 2^w → seeds ≤ 2^w → siteCapacity e (copies*V) seeds ≤ 2^w → edgeCapacity e (copies*E) seeds ≤ 2^w →
        Nat.clog 2 (widthMultiplier e*(copies*W)+1) ≤ w →
        ∃ f : Frame ((Fin copies × (Fin E ⊕ Raw Data V E w w)) ⊕ Words (Seed src.bins lev) e.count w)
          (Result src.bins e d src.word copies V E seeds w),
          (∀ T l, copies*E ≤ T → w ≤ Nat.clog 2 (T+1) → d+1 ≤ l →
            Nat.clog 2 (seeds+copies*E)+(Nat.clog 2 (Fintype.card src.bins.Bin)+keyWidth q (d+2*src.word))+w+1 ≤ l →
            w+Nat.clog 2 (e.count+1)+1 ≤ l →
            f.size ≤ front.bound copies V E w (Fintype.card Data) (Fintype.card src.bins.types) q
              (lev+1) src.word vol T +
              ((1+copies*E*(C*(d+1)^p)+copies*E*Nat.clog 2 (Fintype.card src.bins.Bin)*(2*Fintype.card src.bins.Bin+1)+1) +
                seeds*((sitePattern (n := src.word) src.bins).bins+90*q*(d+2*src.word+1)) +
                (copies*V+copies*E+seeds+1)*F*l^s)) ∧
          ∀ (child : Fin copies → PlacedPack D P bits K (Cube D) (lev+2*src.word))
            (site : ∀ i, (child i).pack.layout.Site ↪ Fin V) (row : ∀ i, (child i).pack.layout.Edge ↪ Fin E)
            (dummy : ∀ i, Fin E → (child i).pack.layout.Site)
            (x : Fin copies × (Fin E ⊕ Raw Data V E w w) → Bool),
            (∀ i, Catalog.PlacedAt S h (child i)) →
            (∀ i j, x (i,.inl j) = true ↔ j ∈ Set.range (row i)) →
            (∀ i, SegmentReady S (child i).pack.layout (site i) (row i) (dummy i) (child i).site field
              (child i).charged (fun j => x (i,.inr j))) →
            (∀ i, (∑ c, (child i).pack.layout.width c) ≤ W) →
            NodeReads src level hk seed child site row dummy x f := by
  obtain ⟨P₀,cut,cost,C,p,F,s,hP,build⟩ := selectedOperands_frames src hm
  refine ⟨P₀,cut,cost,C,p,F,s,hP,?_⟩
  intro P bits lev d copies hd hr level hk hc Data instData V E seeds W w field seed vol q den fit run fitV hn hs he wfits
  obtain ⟨_,f,_,_,size,sem⟩ := build (P:=P) (bits:=bits) lev d copies hd hr level hk hc
    V E seeds W w field seed den fit run fitV hn hs he wfits
  refine ⟨f,size,?_⟩
  intro child site row dummy x good present ready cap
  obtain ⟨L,ω,g,dev,receipt,_,output⟩ := sem child site row dummy x good present ready cap
  exact ⟨L,ω,g,dev,receipt,output⟩

end Shortening.PublicDenseReceipt

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSelectedNodeCost.lean
section

/-!
# Size of a selected combining node

The selector, the dense successor directory, the conjunction of child flags,
and every physical histogram input fit one linear row-count factor times a
polynomial in the address length. The coefficients depend on the prepared
stage and on the permitted polynomial payload width.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SelectedNodeCost

open Cover Cover.Frame Cover.AddressCircuit Hecke Crossing Epoch Shortening Catalog StaticRows
open PreparedBins Framed PublicSegments PublicRelative PublicPopulation PublicParallel
open Packing DirectoryCircuit PublicDirectory BankCircuit VPVNP.VerifierNetwork PublicDenseReceipt
open BorderVNP.PackedHistoryCircuit.Normalized
open scoped Classical BorderVNP.Epoch.Cube

/-- The exact post-selection summand in the gate bound of `selectedReceipt_frames`. -/
def backend (bins bank q n C p F s k V E seeds d l : ℕ) : ℕ :=
  (1 + k*E*(C*(d+1)^p) + k*E*Nat.clog 2 bins*(2*bins+1) + 1) +
    seeds*(bank + 90*q*(d+2*n+1)) + (k*V+k*E+seeds+1)*F*l^s

private theorem lane {r R L p e x b : ℕ} (c : ℕ) (hr : r ≤ R) (hL : 1 ≤ L)
    (hx : x ≤ b*L) (hp : p ≤ e) :
    r*c*x^p ≤ (R*L^e)*(c*b^p) := by
  calc
    _ ≤ R*c*(b*L)^p := Nat.mul_le_mul (Nat.mul_le_mul_right _ hr) (Nat.pow_le_pow_left hx _)
    _ = (R*L^p)*(c*b^p) := by rw [mul_pow]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL hp))

/-- The front-end bound and the actual directory callback yield one joint
budget, including the tree conjunction cost and the exact number of guessed
histogram bits. The selected backend word bound is large enough for both its
address key and its paid-count key. -/
theorem bound_le (a : FrontCosts) (kinds bins bank terms q n G g C p F s : ℕ) :
    ∃ A e : ℕ, ∀ (k V E w data lev d vol T seeds : ℕ),
      k*V ≤ T → k*E ≤ T → w ≤ Nat.clog 2 (T+1) → lev+1 ≤ Nat.clog 2 vol+2 →
      lev+1 = d+2*n → data ≤ G*(lev+1+2*n+1)^g → seeds = vol*bins →
      ∃ l : ℕ, d+1 ≤ l ∧
        Nat.clog 2 (seeds+k*E)+(Nat.clog 2 bins+keyWidth q (d+2*n))+w+1 ≤ l ∧
        w+Nat.clog 2 (terms+1)+1 ≤ l ∧
        a.bound k V E w data kinds q (lev+1) n vol T +
          backend bins bank q n C p F s k V E seeds d l + (2*k+4) + seeds*terms*w ≤
          (k*V+2*(k*E)+k*(vol+1)+seeds+1)*A*(Nat.clog 2 (T+vol+2)+1)^e := by
  obtain ⟨A₀,e₀,front⟩ := a.bound_le kinds q n G g
  let B := Nat.clog 2 (bins+1) + Nat.clog 2 bins + Nat.clog 2 (terms+1) + 360*q + 10
  let e := max e₀ (max p (max s 1))
  let A := A₀ + C*4^p + Nat.clog 2 bins*(2*bins+1) + bank+360*q + F*B^s + terms + 8
  refine ⟨A,e,?_⟩
  intro k V E w data lev d vol T seeds hv hr hw hdepth hlevel hdata hs
  let L := Nat.clog 2 (T+vol+2)+1
  let R := k*V+2*(k*E)+k*(vol+1)+seeds+1
  let U := R*L^e
  have hL : 1 ≤ L := Nat.le_add_left _ _
  have h1 : 1 ≤ e := by dsimp [e]; omega
  have hp : p ≤ e := by dsimp [e]; omega
  have hs' : s ≤ e := by dsimp [e]; omega
  have hfront := front k V E w data (lev+1) vol T hv hr hw hdepth hdata
  have hR : 1 ≤ R := Nat.le_add_left _ _
  have hRU : R ≤ U := Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hL)
  have hrows : k*E ≤ R := by dsimp [R]; omega
  have hseeds : seeds ≤ R := by dsimp [R]; omega
  have hk : k ≤ R := by dsimp [R]; rw [Nat.mul_add, Nat.mul_one]; omega
  have hfront' : a.bound k V E w data kinds q (lev+1) n vol T ≤ U*A₀ := by
    have hx : k*V+2*(k*E)+k*(vol+1)+1 ≤ R := by dsimp [R]; omega
    have hy := Nat.mul_le_mul_right A₀ (Nat.mul_le_mul hx
      (Nat.pow_le_pow_right hL (le_max_left e₀ (max p (max s 1)))))
    apply hfront.trans
    simpa only [U,e,L,Nat.mul_right_comm _ A₀] using hy
  have hbits : w ≤ L := hw.trans ((Nat.clog_mono_right 2 (by omega : T+1 ≤ T+vol+2)).trans (Nat.le_succ _))
  have hlogvol := Nat.clog_mono_right 2 (by omega : vol ≤ T+vol+2)
  have hdeep : d+2*n+1 ≤ 4*L := by dsimp [L]; omega
  have hd : d+1 ≤ 4*L := by omega
  have hkey : keyWidth q (d+2*n) ≤ 360*q*L := by
    change q*(30*(d+2*n+1)*3) ≤ _
    calc
      _ = 90*q*(d+2*n+1) := by ring
      _ ≤ 90*q*(4*L) := Nat.mul_le_mul_left _ hdeep
      _ = _ := by ring
  have hsort : Nat.clog 2 (seeds+k*E) ≤ Nat.clog 2 (bins+1)+L := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    have hcap : seeds+k*E ≤ (bins+1)*(T+vol+2) := by rw [hs]; nlinarith only [hr]
    exact hcap.trans (Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) ((Nat.le_pow_clog (by decide) _).trans
      (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_succ _))))
  have hbank := Nat.le_mul_of_pos_right (Nat.clog 2 bins) hL
  have hterms := Nat.le_mul_of_pos_right (Nat.clog 2 (terms+1)) hL
  have hsort' := Nat.le_mul_of_pos_right (Nat.clog 2 (bins+1)) hL
  let l := B*L
  have hbackend :
      d+1 ≤ l ∧ Nat.clog 2 (seeds+k*E)+(Nat.clog 2 bins+keyWidth q (d+2*n))+w+1 ≤ l ∧
        w+Nat.clog 2 (terms+1)+1 ≤ l := by
    simp only [l,B,Nat.add_mul]
    omega
  refine ⟨l,hbackend.1,hbackend.2.1,hbackend.2.2,?_⟩
  have hreader := lane C hrows hL hd hp
  have hbin := Nat.mul_le_mul_right (Nat.clog 2 bins*(2*bins+1)) (hrows.trans hRU)
  have hseed := Nat.mul_le_mul_right bank (hseeds.trans hRU)
  have hcoord := lane (90*q) hseeds hL hdeep h1
  have hbe : k*V+k*E+seeds+1 ≤ R := by dsimp [R]; omega
  have htable := lane F hbe hL (show l ≤ B*L from le_rfl) hs'
  have hwords := lane terms hseeds hL (show w ≤ 1*L by simpa using hbits) h1
  simp only [pow_one, Nat.mul_one] at hcoord hwords
  change _ ≤ U*_ at hreader hcoord htable hwords
  have hflags := hk.trans hRU
  have hunit := hR.trans hRU
  calc
    _ ≤ U*A := by
      unfold backend
      dsimp only [A]
      nlinarith only [hfront',hreader,hbin,hseed,hcoord,htable,hwords,hflags,hunit]
    _ = _ := by dsimp only [U,R,L]; ring

universe u

variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m}
    {S : Finset (HyperbolicHost (Cube D))} {h H ν : ℝ} (src : SourceTemplate e h H ν S)

set_option maxHeartbeats 2100000 in
/-- An actual selected frame with its gate, validity-flag and count-input
budget. Its full receipt for the physical successor is retained. The choice
of the frame precedes the expanded bound `T`, so one can use any such bound,
including an exponential of the word length. -/
theorem selectedReceipt_envelope (hm : 0 < m) (G g : ℕ) :
    ∃ P₀ cut A p : ℕ, 0 < P₀ ∧
      ∀ {P : Type} {bits : P → ℕ} (lev d k : ℕ) (_ : src.floor ≤ lev) (_ : 1 ≤ d)
        (level : lev+1 = d+2*src.word) (hk : 0 < k) (_ : cut ≤ lev+1+2*src.word)
        {Data : Type} [Fintype Data] (V E seeds W w : ℕ)
        (field : FieldBit (↥S) (Cube D) (lev+2*src.word+1) → Data)
        (seed : ((Cube D → Deck (d+2*src.word)) × src.bins.Bin) ≃ Fin seeds),
        let vol := Fintype.card (Cube D → Deck (lev+1))
        P₀ < 2^w → W < 2^w → packRunWidth vol P₀ k W ≤ w →
        k*V ≤ 2^w → seeds ≤ 2^w → siteCapacity e (k*V) seeds ≤ 2^w →
        edgeCapacity e (k*E) seeds ≤ 2^w → Nat.clog 2 (widthMultiplier e*(k*W)+1) ≤ w →
        ∃ f : Frame ((Fin k × (Fin E ⊕ Raw Data V E w w)) ⊕ Words (Seed src.bins lev) e.count w)
          (Result src.bins e d src.word k V E seeds w),
          (∀ T : ℕ, k*V ≤ T → k*E ≤ T → w ≤ Nat.clog 2 (T+1) →
            Fintype.card Data ≤ G*(lev+1+2*src.word+1)^g →
            f.size + (2*k+4) + Fintype.card (Words (Seed src.bins lev) e.count w) ≤
              (k*V+2*(k*E)+k*(vol+1)+seeds+1)*A*(Nat.clog 2 (T+vol+2)+1)^p) ∧
          ∀ (child : Fin k → PlacedPack D P bits K (Cube D) (lev+2*src.word))
            (site : ∀ i, (child i).pack.layout.Site ↪ Fin V) (row : ∀ i, (child i).pack.layout.Edge ↪ Fin E)
            (dummy : ∀ i, Fin E → (child i).pack.layout.Site)
            (x : Fin k × (Fin E ⊕ Raw Data V E w w) → Bool),
            (∀ i, Catalog.PlacedAt S h (child i)) →
            (∀ i j, x (i,.inl j) = true ↔ j ∈ Set.range (row i)) →
            (∀ i, SegmentReady S (child i).pack.layout (site i) (row i) (dummy i) (child i).site field
              (child i).charged (fun j => x (i,.inr j))) →
            (∀ i, (∑ c, (child i).pack.layout.width c) ≤ W) →
            NodeReads src level hk seed child site row dummy x f := by
  obtain ⟨P₀,cut,a,C,b,F,s,hP,build⟩ := selectedReceipt_frames src hm
  let q := Fintype.card (Cube D)
  let bins := Fintype.card src.bins.Bin
  let bank := (sitePattern (n := src.word) src.bins).bins
  obtain ⟨A,p,cost⟩ := bound_le a (Fintype.card src.bins.types) bins bank e.count q src.word G g C b F s
  refine ⟨P₀,cut,A,p,hP,?_⟩
  intro P bits lev d k hd hpos level hk hcut Data instData V E seeds W w field seed vol den fits run hv hn hs he hw
  obtain ⟨f,gate,read⟩ := build (P := P) (bits := bits) lev d k hd hpos level hk hcut V E seeds W w
    field seed den fits run hv hn hs he hw
  refine ⟨f,?_,read⟩
  intro T hV hE width data
  have hdepth := depth_le_clog_tiles (Cube D) (lev+1)
  have hseed : Fintype.card (Seed src.bins lev) = seeds := by
    simpa only [Fintype.card_fin] using Fintype.card_congr ((seedLevel level).trans seed)
  have hvol : seeds = vol*bins := by simpa only [Seed,Fintype.card_prod] using hseed.symm
  have words : Fintype.card (Words (Seed src.bins lev) e.count w) = seeds*e.count*w := by
    simp only [Words,Fintype.card_prod,Fintype.card_fin,hseed,Nat.mul_assoc]
  obtain ⟨l,hd',hkey,hterms,ineq⟩ := cost k V E w (Fintype.card Data) lev d vol T seeds hV hE width
    hdepth level data hvol
  have hg := gate T l hE width hd' hkey hterms
  rw [words]
  exact (Nat.add_le_add_right (Nat.add_le_add_right hg (2*k+4)) _).trans ineq

end Packing.SelectedNodeCost

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryNamedReceipt.lean
section

/-! # Installing the genuinely selected public pass on its assigned child states

The child's stored directory, exact pin assignment and measured tensor are
read together. One execution of the selector fixes the labels, samples and
sorted input before any histogram word. For each attained histogram the
saved dense physical pack and the actual kernel output satisfy the next
directory and catalog contracts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.NamedReceipt

open Cover Cover.Frame Cover.AddressCircuit Crossing Packing Shortening StaticRows CombiningStep
open Epoch Catalog PreparedBins PublicDenseReceipt PublicSegments PublicParallel PublicDirectory
open PublicRelative ParseBatchSort BankCircuit VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m}
    {S : Finset (HyperbolicHost (Cube D))} {h H ν : ℝ} (src : SourceTemplate e h H ν S)
    {lev d k V E seeds w : ℕ} {Data P : Type} [Fintype Data] {bits : P → ℕ} {Extra : Type*}

/-- All named predecessor data of the selected kernel, including its immutable local payload. -/
abbrev Child := NamedState D P bits K (lev+2*src.word) V E (Fin E ⊕ Raw Data V E w w) Extra

/-- Raw boolean coordinates of the canonical histogram for the sorted physical stage. -/
noncomputable def word {I Bin : Type} [Fintype I] [Fintype Bin] {level old : ℕ}
    {child : Fin k → PlacedPack D P bits K I old} (stage : Stage m Bin level child)
    (room : ∀ a, stage.matched a < 2^w) (hist : stage.Index e) :
    Words ((I → Deck (level+1)) × Bin) e.count w → Bool :=
  let raw := ((branches e stage.matched room).symm hist).val
  fun z => raw z.1 z.2.1 z.2.2

/-- The selected histogram is recovered at every physical seed and term. -/
theorem word_value {I Bin : Type} [Fintype I] [Fintype Bin] {level old : ℕ}
    {child : Fin k → PlacedPack D P bits K I old} (stage : Stage m Bin level child)
    (room : ∀ a, stage.matched a < 2^w) (hist : stage.Index e) (a : (I → Deck (level+1)) × Bin) (t : Fin e.count) :
    (hist a).val t = value (fun j => word stage room hist (a,t,j)) := by
  let E := branches e stage.matched room
  let g := E.symm hist
  have hv := branches_count e stage.matched room g a t
  change (E g a).val t = _ at hv
  rw [show E g = hist from E.apply_symm_apply hist] at hv
  exact hv

omit [Field K] in
/-- Uniform room for the matched-size words at any installed physical step,
derived from the true expanded cable widths of its input children. -/
theorem room_of_total {I Bin : Type} [Fintype I] [Fintype Bin] {level old : ℕ}
    {child : Fin k → PlacedPack D P bits K I old} (stage : Stage m Bin level child)
    (hm : 0 < m) (W : ℕ) (widths : ∀ i, (∑ z, (child i).pack.layout.width z) ≤ W)
    (fits : k*W < 2^w) : ∀ a, stage.matched a < 2^w := by
  have total : (∑ c, (Normalized.raw child).layout.width c) ≤ k*W := by
    change (∑ c : Σ i, (child i).pack.layout.Edge, (child c.1).pack.layout.width c.2) ≤ _
    rw [Fintype.sum_sigma]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => widths i)
  intro a
  rw [Stage.matched_eq]
  apply (blocks_le_donor _ _ _ hm a).trans_lt
  rw [SeedIntervals.count_eq_sum]
  apply lt_of_le_of_lt _ (total.trans_lt fits)
  exact Finset.sum_le_sum fun z _ => by split <;> first | exact le_rfl | exact Nat.zero_le _

set_option maxHeartbeats 1500000 in
/-- Choose the certified stage at one fixed array of named inputs. The returned
flag and next directory work for all guesses at those very inputs, and each saved
state uses the actual output words. The closure and stage receipts refer to this
same chosen crossing, with the sparse row IDs of the actual child states. -/
theorem install_at_named (hm : 0 < m) (level : lev+1=d+2*src.word) (hk : 0<k)
    (seed : ((Cube D → Deck (d+2*src.word)) × src.bins.Bin) ≃ Fin seeds)
    (child : Fin k → Child (src := src) (P := P) (bits := bits) (Data := Data)
      (lev := lev) (V := V) (E := E) (w := w) (Extra := Extra))
    (f : Frame ((Fin k × (Fin E ⊕ Raw Data V E w w)) ⊕ Words (PublicDenseReceipt.Seed src.bins lev) e.count w)
      (PublicDenseReceipt.Result src.bins e d src.word k V E seeds w))
    (read : NodeReads src level hk seed (fun i => (child i).placed) (fun i => (child i).names.sites)
      (fun i => (child i).names.cables) (fun i => (child i).names.dummy) (fun z => (child z.1).words z.2) f)
    (W : ℕ) (widths : ∀ i, (∑ z, (child i).placed.pack.layout.width z) ≤ W) (fits : k*W < 2^w) :
    let input := fun i => (child i).placed
    let oldWords := fun z : Fin k × (Fin E ⊕ Raw Data V E w w) => (child z.1).words z.2
    let slot := parallelName (fun i => (child i).names.cables)
    ∃ (sel : src.SelectionAt (d := lev) rfl input hk) (stage : Stage m src.bins.Bin lev input)
      (names : ∀ hist : stage.Index e, Directory (stage.result e hist)
        (siteCapacity e (k*V) seeds) (edgeCapacity e (k*E) seeds)),
      src.ReceiptAt rfl input hk sel ⟨k*E,slot⟩ stage ∧
      (∀ hist, (names hist).sites = siteRows e stage.input (parallelName fun i => (child i).names.sites)
        ((seedLevel level).trans seed).toEmbedding) ∧
      (∀ hist z, ((names hist).cables z).val = stage.cableNumber e ((seedLevel level).trans seed).toEmbedding hist z) ∧
      ∃ room : ∀ a, stage.matched a < 2^w,
        (∀ z, f.eval (Sum.elim oldWords z) (.inr ()) = true ↔ Accepted e stage.matched (fun a t j => z (a,t,j))) ∧
        ∀ hist : stage.Index e,
          let dir := names hist
          let bits' := f.eval (Sum.elim oldWords (word stage room hist)) ∘ Sum.inl
          dir.dense.Reads (src.bins.successorSites src.word e)
            (segmentField (factorEnum D) (src.bins.successorSites src.word e) level) bits' ∧
          PlacedAt (src.bins.successorSites src.word e) h ((stage.result e hist).dense dir.cables) := by
  intro input oldWords slot
  obtain ⟨L,ω,g,dev,⟨R⟩,run⟩ := read
  let stage := src.bins.densePlacedStep input L ω slot g
  let id := (seedLevel level).trans seed
  let dummy := nextDummy e (Normalized.raw input) slot (parallelDummy fun i => (child i).names.dummy) id
  let dir := stage.directory e (parallelName fun i => (child i).names.sites) id.toEmbedding dummy
  let sel : src.Selection input hk := ⟨L,ω,dev⟩
  let room := room_of_total stage hm W widths fits
  refine ⟨sel,stage,dir,⟨R⟩,fun _ => rfl,fun _ _ => rfl,room,fun z => (run z).1,?_⟩
  intro hist
  exact ⟨(run (word stage room hist)).2 hist (word_value stage room hist),
    (R.closure hist).dense (dir hist).cables⟩

set_option maxHeartbeats 1500000 in
/-- The selected histogram guard and saved geometric state on the literal predecessor pins. -/
theorem install_at (hm : 0 < m) (level : lev+1=d+2*src.word) (hk : 0<k)
    (seed : ((Cube D → Deck (d+2*src.word)) × src.bins.Bin) ≃ Fin seeds)
    (child : Fin k → Child (src := src) (P := P) (bits := bits) (Data := Data)
      (lev := lev) (V := V) (E := E) (w := w) (Extra := Extra))
    (f : Frame ((Fin k × (Fin E ⊕ Raw Data V E w w)) ⊕ Words (PublicDenseReceipt.Seed src.bins lev) e.count w)
      (PublicDenseReceipt.Result src.bins e d src.word k V E seeds w))
    (read : NodeReads src level hk seed (fun i => (child i).placed) (fun i => (child i).names.sites)
      (fun i => (child i).names.cables) (fun i => (child i).names.dummy) (fun z => (child z.1).words z.2) f)
    (W : ℕ) (widths : ∀ i, (∑ z, (child i).placed.pack.layout.width z) ≤ W) (fits : k*W < 2^w) :
    let input := fun i => (child i).placed
    let oldWords := fun z : Fin k × (Fin E ⊕ Raw Data V E w w) => (child z.1).words z.2
    let slot := parallelName (fun i => (child i).names.cables)
    ∃ (sel : src.SelectionAt (d := lev) rfl input hk) (stage : Stage m src.bins.Bin lev input)
      (names : ∀ hist : stage.Index e, Directory (stage.result e hist)
        (siteCapacity e (k*V) seeds) (edgeCapacity e (k*E) seeds)),
      src.ReceiptAt rfl input hk sel ⟨k*E,slot⟩ stage ∧
      ∃ room : ∀ a, stage.matched a < 2^w,
        (∀ z, f.eval (Sum.elim oldWords z) (.inr ()) = true ↔ Accepted e stage.matched (fun a t j => z (a,t,j))) ∧
        ∀ hist : stage.Index e,
          let dir := names hist
          let bits' := f.eval (Sum.elim oldWords (word stage room hist)) ∘ Sum.inl
          dir.dense.Reads (src.bins.successorSites src.word e)
            (segmentField (factorEnum D) (src.bins.successorSites src.word e) level) bits' ∧
          PlacedAt (src.bins.successorSites src.word e) h ((stage.result e hist).dense dir.cables) := by
  obtain ⟨sel,stage,names,receipt,_,_,rest⟩ := install_at_named src hm level hk seed child f read W widths fits
  exact ⟨sel,stage,names,receipt,rest⟩

end PackedHistoryCircuit.Normalized.NamedReceipt

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenPublicNamedOperands.lean
section

/-! # Installing the selected numerical population and geometry on the same named child states -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.NamedReceipt

open Cover Cover.Frame Cover.AddressCircuit Crossing Packing Shortening StaticRows CombiningStep
open Epoch Catalog PreparedBins PublicDenseReceipt PublicSegments PublicParallel PublicDirectory
open PublicRelative ParseBatchSort BankCircuit VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m}
    {S : Finset (HyperbolicHost (Cube D))} {h H ν : ℝ} (src : SourceTemplate e h H ν S)
    {lev d k V E seeds w : ℕ} {Data P : Type} [Fintype Data] {bits : P → ℕ} {Extra : Type*}

set_option maxHeartbeats 1500000 in
/-- Choose the certified stage at one fixed array of named inputs. The returned
flag and next directory work for all guesses at those very inputs, and each saved
state uses the actual output words. The closure and stage receipts refer to this
same chosen crossing, with the sparse row IDs of the actual child states. -/
theorem install_operands_at_named (hm : 0 < m) (level : lev+1=d+2*src.word) (hk : 0<k)
    (seed : ((Cube D → Deck (d+2*src.word)) × src.bins.Bin) ≃ Fin seeds)
    (child : Fin k → Child (src := src) (P := P) (bits := bits) (Data := Data)
      (lev := lev) (V := V) (E := E) (w := w) (Extra := Extra))
    (O : Operands (Fin k × (Fin E ⊕ Raw Data V E w w)) (Seed src.bins lev) D (k*E) w)
    (f : Frame ((Fin k × (Fin E ⊕ Raw Data V E w w)) ⊕ Words (PublicDenseReceipt.Seed src.bins lev) e.count w)
      (PublicDenseReceipt.Result src.bins e d src.word k V E seeds w))
    (read : OperandNodeReads src O level hk seed (fun i => (child i).placed) (fun i => (child i).names.sites)
      (fun i => (child i).names.cables) (fun i => (child i).names.dummy) (fun z => (child z.1).words z.2) f)
    (W : ℕ) (widths : ∀ i, (∑ z, (child i).placed.pack.layout.width z) ≤ W) (fits : k*W < 2^w) :
    let input := fun i => (child i).placed
    let oldWords := fun z : Fin k × (Fin E ⊕ Raw Data V E w w) => (child z.1).words z.2
    let slot := parallelName (fun i => (child i).names.cables)
    ∃ (sel : src.SelectionAt (d := lev) rfl input hk) (stage : Stage m src.bins.Bin lev input)
      (names : ∀ hist : stage.Index e, Directory (stage.result e hist)
        (siteCapacity e (k*V) seeds) (edgeCapacity e (k*E) seeds)),
      src.ReceiptAt rfl input hk sel ⟨k*E,slot⟩ stage ∧
      (∀ hist, (names hist).sites = siteRows e stage.input (parallelName fun i => (child i).names.sites)
        ((seedLevel level).trans seed).toEmbedding) ∧
      (∀ hist z, ((names hist).cables z).val = stage.cableNumber e ((seedLevel level).trans seed).toEmbedding hist z) ∧
      O.OnStage e stage (parallelName fun i => (child i).names.sites) slot ((seedLevel level).trans seed) oldWords ∧
      ∃ room : ∀ a, stage.matched a < 2^w,
        (∀ z, f.eval (Sum.elim oldWords z) (.inr ()) = true ↔ Accepted e stage.matched (fun a t j => z (a,t,j))) ∧
        ∀ hist : stage.Index e,
          let dir := names hist
          let bits' := f.eval (Sum.elim oldWords (word stage room hist)) ∘ Sum.inl
          dir.dense.Reads (src.bins.successorSites src.word e)
            (segmentField (factorEnum D) (src.bins.successorSites src.word e) level) bits' ∧
          PlacedAt (src.bins.successorSites src.word e) h ((stage.result e hist).dense dir.cables) := by
  intro input oldWords slot
  obtain ⟨L,ω,g,dev,⟨R⟩,operands,run⟩ := read
  let stage := src.bins.densePlacedStep input L ω slot g
  let id := (seedLevel level).trans seed
  let dummy := nextDummy e (Normalized.raw input) slot (parallelDummy fun i => (child i).names.dummy) id
  let dir := stage.directory e (parallelName fun i => (child i).names.sites) id.toEmbedding dummy
  let sel : src.Selection input hk := ⟨L,ω,dev⟩
  let room := room_of_total stage hm W widths fits
  refine ⟨sel,stage,dir,⟨R⟩,fun _ => rfl,fun _ _ => rfl,operands,room,fun z => (run z).1,?_⟩
  intro hist
  exact ⟨(run (word stage room hist)).2 hist (word_value stage room hist),
    (R.closure hist).dense (dir hist).cables⟩

end PackedHistoryCircuit.Normalized.NamedReceipt

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenEnrichedKernelPins.lean
section

/-! # Reindexing a physical stage's occupied rows and histogram wires for the named history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.NamedKernel

open Crossing Cover Cover.Frame Cover.AddressCircuit Epoch Packing Shortening Shortening.Adaptive
open Shortening.PublicRelative Shortening.PublicSegments Shortening.PreparedBins Shortening.StaticRows Physical
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube

/-- The occupied cable directory and the raw table stored at one layer. -/
noncomputable abbrev Pins {D : ℕ} (S : Finset (HyperbolicHost (Cube D))) (l V E w : ℕ) :=
  Fin E ⊕ Raw (ProductSlots (Fintype.card (Cube D)) l ⊕ ↥S) V E w w

/-- Express the same native row pin using its schedule's level, catalog and rectangle sizes. -/
def outputPin {D V E V' E' l l' w : ℕ} {S S' : Finset (HyperbolicHost (Cube D))}
    (hl : l'=l) (hs : S'=S) (hv : V'=V) (he : E'=E) : Pins S' l' V' E' w → Pins S l V E w := by
  cases hl; cases hs; cases hv; cases he
  exact id

/-- Store the literal site and cable numbers in the equal schedule rectangle. -/
def directoryAt {D V E V' E' lev : ℕ} {K : Type*} {P : Type} {bits : P → ℕ}
    {pack : PlacedPack D P bits K (Cube D) lev} (hv : V'=V) (he : E'=E) (dir : Directory pack V E) :
    Directory pack V' E' := by cases hv; cases he; exact dir

/-- The numeric public site address is preserved by a rectangle cast. -/
theorem directoryAt_site {D V E V' E' lev : ℕ} {K : Type*} {P : Type} {bits : P → ℕ}
    {pack : PlacedPack D P bits K (Cube D) lev} (hv : V'=V) (he : E'=E) (dir : Directory pack V E)
    (v : pack.pack.layout.Site) : ((directoryAt hv he dir).sites v).val = (dir.sites v).val := by
  cases hv; cases he; rfl

/-- Reindexing to the scheduled dimensions retains every numerical cable row. -/
theorem directoryAt_cable {D V E V' E' lev : ℕ} {K : Type*} {P : Type} {bits : P → ℕ}
    {pack : PlacedPack D P bits K (Cube D) lev} (hv : V'=V) (he : E'=E) (dir : Directory pack V E)
    (z : pack.pack.layout.Edge) : ((directoryAt hv he dir).cables z).val = (dir.cables z).val := by
  cases hv; cases he; rfl

/-- Dense save reads the same physical row data after the source path's
depth, catalog and rectangle equalities. -/
theorem directoryAt_reads {D V E V' E' lev l w : ℕ} {K : Type*} {P : Type} {bits : P → ℕ}
    {S S' : Finset (HyperbolicHost (Cube D))} {pack : PlacedPack D P bits K (Cube D) lev}
    (hl : lev+1=l) (hs : S'=S) (hv : V'=V) (he : E'=E) (dir : Directory pack V E)
    (y : Pins S l V E w → Bool) (h : dir.dense.Reads S (segmentField (factorEnum D) S hl) y) :
    (directoryAt hv he dir).dense.Reads S' (segmentField (factorEnum D) S' rfl)
      (y ∘ outputPin hl hs hv he) := by
  cases hl; cases hs; cases hv; cases he
  exact h

variable {X Y G T T' : Type} [Fintype X] [Fintype Y] [Fintype G] [Fintype T] [Fintype T']

/-- Relabel the physical guesses and stored rows by their scheduled public
pins. The selected physical computation and guard share their original gates. -/
noncomputable def scheduled (f : Frame (X ⊕ Y) (T ⊕ Unit)) (guess : Y → G) (out : T' → T) :
    Frame (X ⊕ G) (T' ⊕ Unit) :=
  (f.subst (Frame.initial (Sum.map id guess))).select (Sum.map out id)

/-- The complete literal native gate count is preserved. -/
theorem scheduled_size (f : Frame (X ⊕ Y) (T ⊕ Unit)) (guess : Y → G) (out : T' → T) :
    (scheduled f guess out).size = f.size := by simp [scheduled]

/-- A scheduled assignment is read at the native histogram word coordinates. -/
theorem scheduled_eval (f : Frame (X ⊕ Y) (T ⊕ Unit)) (guess : Y → G) (out : T' → T)
    (x : X → Bool) (g : G → Bool) :
    (scheduled f guess out).eval (Sum.elim x g) = (f.eval (Sum.elim x (g ∘ guess))) ∘ Sum.map out id := by
  have hread : (Frame.initial (Sum.map (id : X → X) guess)).eval (Sum.elim x g) = Sum.elim x (g ∘ guess) := by
    funext j
    cases j <;> simp
  funext j
  simp only [scheduled,Frame.select_eval,Frame.subst_eval,hread,Function.comp_apply]

variable {D m b k : ℕ} [NeZero D] {K : Type*} [Field K] {P : Type} {bits : P → ℕ}
    {e : PaidIdentity K D m} {B : Fin b → Type} [∀ i, Fintype (B i)] {lev w : ℕ → ℕ}

omit [NeZero D] [∀ i, Fintype (B i)] in
/-- Native count bits use the same index and physical seed as the history codec. -/
theorem fields_at_pin (i : Fin b) (g : Pin (Cube D) B lev e.count w i.val → Bool)
    (a : Seed (Cube D) B lev i) (t : Fin e.count) (j : Fin (w i.val)) :
    (g ∘ pinEquiv (e := e) w i) (a,t,j) = fields (e := e) w i g a t j := rfl

/-- The actual histogram encoded through scheduled pins pulls back to the
very word emitted by the physical branch encoder. -/
theorem word_at_pin (i : Fin b) {child : Fin k → PlacedPack D P bits K (Cube D) (lev i.val)}
    (s : Stage m (B i) (lev (i.val+1)) child) (room : ∀ a, s.matched a < 2^(w i.val)) (hist : s.Index e) :
    let g := (fields (B := B) (I := Cube D) (depth := lev) (e := e) w i).symm
      ((BankCircuit.branches e s.matched room).symm hist).val
    g ∘ pinEquiv (e := e) w i = NamedReceipt.word s room hist := by
  intro g
  funext ⟨a,t,j⟩
  rw [fields_at_pin]
  exact congrFun (congrFun (congrFun ((fields (e := e) w i).apply_symm_apply _) a) t) j

end PackedHistoryCircuit.Normalized.NamedKernel

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenEnrichedNode.lean
section

/-!
# Scheduled named-state form of the actual selected combining circuit

The occupied site/cable input and the output use the depth and catalog of
their own schedule level. Equality of public depths and rectangle dimensions
identifies the literal serializer rows. The physical guard and the saved
directory refer to the stage selected from the exact assigned child bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourceTemplate

open Crossing Cover Cover.Frame Cover.AddressCircuit Epoch Hecke Packing Shortening Shortening.Adaptive
open Shortening.PublicRelative Shortening.PublicSegments Shortening.PublicDenseReceipt Shortening.PublicParallel
open Shortening.PreparedBins Shortening.StaticRows BankCircuit NamedKernel
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube

universe u v
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m}
    {S : Finset (HyperbolicHost (Cube D))} {h H ν : ℝ} (src : SourceTemplate e h H ν S)
    {P : Type} {bits : P → ℕ}

/-- A single exact physical stage on canonical named state pins at arbitrary
scheduled levels. All child arrays and directories are supplied literally. -/
def NodeRun {old lev k V E V' E' w : ℕ} (hold : old = lev+2*src.word)
    (hk : 0 < k) (S' : Finset (HyperbolicHost (Cube D))) (widthCap : ℕ)
    (f : Frame ((Fin k × Pins S (old+1) V E w) ⊕ Words (Seed src.bins lev) e.count w)
      (Pins S' (lev+1) V' E' w ⊕ Unit)) : Prop :=
  ∃ seeds : ℕ, ∃ seed : Seed src.bins lev ≃ Fin seeds,
  ∃ O : Operands (Fin k × Pins S (old+1) V E w) (Seed src.bins lev) D (k*E) w,
    O.keyBits = operandBits D src.bins.Bin lev ∧ O.frame.size ≤ f.size ∧
  ∀ {Extra : Type v} (child : Fin k → NamedState D P bits K old V E (Pins S (old+1) V E w) Extra),
    (∀ i, Catalog.PlacedAt S h (child i).placed) →
    (∀ i, (child i).names.Reads S (segmentField (factorEnum D) S rfl) (child i).words) →
    (∀ i, (∑ a, (child i).placed.pack.layout.width a) ≤ widthCap) →
    let input := fun i => (child i).placed
    let oldWords := fun z : Fin k × Pins S (old+1) V E w => (child z.1).words z.2
    let before : CableSlots (raw input) := ⟨k*E,parallelName fun i => (child i).names.cables⟩
    ∃ (sel : src.SelectionAt hold input hk) (s : Stage m src.bins.Bin lev input)
      (dir : ∀ hist : s.Index e, Directory (s.result e hist) V' E'),
      src.ReceiptAt hold input hk sel before s ∧
      (∀ hist v,
        ((dir hist).sites v).val = (siteRows e s.input (parallelName fun i => (child i).names.sites) seed.toEmbedding v).val) ∧
      (∀ hist z, ((dir hist).cables z).val = s.cableNumber e seed.toEmbedding hist z) ∧
      O.OnStage e s (parallelName fun i => (child i).names.sites) before.number seed oldWords ∧
      ∃ room : ∀ a, s.matched a < 2^w,
      (∀ z, f.eval (Sum.elim oldWords z) (.inr ()) = true ↔ Accepted e s.matched (fun a t j => z (a,t,j))) ∧
      ∀ hist : s.Index e, (dir hist).dense.Reads S' (segmentField (factorEnum D) S' rfl)
        (f.eval (Sum.elim oldWords (NamedReceipt.word s room hist)) ∘ Sum.inl)

/-- Install the actual compiled receipt on canonical named pins. It uses the
native stage's exact number of gates and accepts exactly the same word tuples. -/
theorem node_from_native {lev d k V E seeds w widthCap : ℕ} (hm : 0 < m) (hk : 0 < k)
    (level : lev+1=d+2*src.word) (seed : ((Cube D → Deck (d+2*src.word)) × src.bins.Bin) ≃ Fin seeds)
    {S' : Finset (HyperbolicHost (Cube D))} (hs : S'=src.bins.successorSites src.word e)
    {V' E' : ℕ} (hv : V'=siteCapacity e (k*V) seeds) (he : E'=edgeCapacity e (k*E) seeds)
    (fits : k*widthCap < 2^w)
    (f : Frame ((Fin k × Pins S (lev+2*src.word+1) V E w) ⊕ Words (Seed src.bins lev) e.count w)
      (PublicDenseReceipt.Result src.bins e d src.word k V E seeds w))
    (O : Operands (Fin k × Pins S (lev+2*src.word+1) V E w) (Seed src.bins lev) D (k*E) w)
    (keySize : O.keyBits = operandBits D src.bins.Bin lev) (work : O.frame.size ≤ f.size)
    (native : ∀ {Extra : Type v} (child : Fin k → NamedState D P bits K (lev+2*src.word) V E
        (Pins S (lev+2*src.word+1) V E w) Extra), (∀ i, Catalog.PlacedAt S h (child i).placed) →
      (∀ i, (child i).names.Reads S (segmentField (factorEnum D) S rfl) (child i).words) →
      (∀ i, (∑ a, (child i).placed.pack.layout.width a) ≤ widthCap) →
      OperandNodeReads src O level hk seed (fun i => (child i).placed) (fun i => (child i).names.sites)
        (fun i => (child i).names.cables) (fun i => (child i).names.dummy) (fun z => (child z.1).words z.2) f) :
    ∃ f' : Frame ((Fin k × Pins S (lev+2*src.word+1) V E w) ⊕ Words (Seed src.bins lev) e.count w)
        (Pins S' (lev+1) V' E' w ⊕ Unit),
      f'.size = f.size ∧ NodeRun.{u,v} (P := P) (bits := bits) src rfl hk S' widthCap f' := by
  let back := outputPin (w := w) level hs hv he
  let kernel := scheduled f id back
  refine ⟨kernel,scheduled_size f id back,?_⟩
  refine ⟨seeds,(seedLevel level).trans seed,O,keySize,work.trans_eq (scheduled_size f id back).symm,?_⟩
  intro Extra child prep ready cap
  obtain ⟨sel,s,dir,receipt,sites,cables,operands,room,guard,next⟩ := NamedReceipt.install_operands_at_named src hm level hk seed child O f
    (native child prep ready cap) widthCap cap fits
  let oldWords := fun z : Fin k × Pins S (lev+2*src.word+1) V E w => (child z.1).words z.2
  refine ⟨sel,s,fun q => directoryAt hv he (dir q),receipt,?_,?_,operands,room,?_,?_⟩
  · intro hist v
    exact (directoryAt_site hv he (dir hist) v).trans (congrArg (fun rows => (rows v).val) (sites hist))
  · intro hist z
    exact (directoryAt_cable hv he (dir hist) z).trans (cables hist z)
  · intro z
    have hx : kernel.eval (Sum.elim oldWords z) (.inr ()) = f.eval (Sum.elim oldWords z) (.inr ()) :=
      congrFun (scheduled_eval f id back oldWords z) (.inr ())
    rw [hx]
    exact guard z
  · intro hist
    let z := NamedReceipt.word s room hist
    let data := f.eval (Sum.elim oldWords z) ∘ Sum.inl
    have bitsOut : kernel.eval (Sum.elim oldWords z) ∘ Sum.inl = data ∘ back := by
      funext j
      exact congrFun (scheduled_eval f id back oldWords z) (.inl j)
    rw [bitsOut]
    exact directoryAt_reads level hs hv he (dir hist) data (next hist).1

end PackedHistoryCircuit.Normalized.SourceTemplate

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenEnrichedNodeFrame.lean
section

/-! # Compiling a scheduled node on the actual named child arrays

The dense-receipt circuit reads the canonical product tile and catalog fields
from the children's stored pins. Reindexing its outputs to the scheduled
successor rectangle preserves the gate count, the selected receipt, and the
accepted history words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourceTemplate

open Crossing Cover Cover.Frame Cover.AddressCircuit Epoch Hecke Packing Shortening Shortening.Adaptive
open Shortening.PublicRelative Shortening.PublicSegments Shortening.PublicDenseReceipt Shortening.PublicParallel
open Shortening.PreparedBins Shortening.StaticRows BankCircuit NamedKernel
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube

universe u v
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m}
    {S : Finset (HyperbolicHost (Cube D))} {h H ν : ℝ} (src : SourceTemplate e h H ν S)

/-- A single choice of compiler constants covers every scheduled depth and
rectangle. The circuit reads the supplied named predecessor words and returns
the scheduled-node semantics for all accepted histograms, with precisely the
native front-end and dense serializer gate bound. -/
theorem scheduledNode_frames (hm : 0 < m) :
    ∃ P₀ cut : ℕ, ∃ front : FrontCosts, ∃ C p F s : ℕ, 0 < P₀ ∧
      ∀ {P : Type} {bits : P → ℕ} (old lev d k : ℕ) (hold : old=lev+2*src.word)
        (_ : src.floor ≤ lev) (_ : 1 ≤ d) (_ : lev+1=d+2*src.word) (hk : 0<k)
        (_ : cut ≤ old+1) (V E V' E' seeds W w : ℕ) (S' : Finset (HyperbolicHost (Cube D)))
        (_ : S'=src.bins.successorSites src.word e)
        (_ : V'=siteCapacity e (k*V) seeds) (_ : E'=edgeCapacity e (k*E) seeds)
        (_ : ((Cube D → Deck (d+2*src.word)) × src.bins.Bin) ≃ Fin seeds),
        let vol := Fintype.card (Cube D → Deck (lev+1))
        let q := Fintype.card (Cube D)
        let data := Fintype.card (ProductSlots q (old+1) ⊕ ↥S)
        P₀ < 2^w → k*W < 2^w → packRunWidth vol P₀ k W ≤ w →
        k*V ≤ 2^w → seeds ≤ 2^w → V' ≤ 2^w → E' ≤ 2^w →
        Nat.clog 2 (DirectoryCircuit.widthMultiplier e*(k*W)+1) ≤ w →
        ∃ f : Frame ((Fin k × Pins S (old+1) V E w) ⊕ Words (Seed src.bins lev) e.count w)
          (Pins S' (lev+1) V' E' w ⊕ Unit),
          (∀ T l, k*E ≤ T → w ≤ Nat.clog 2 (T+1) → d+1 ≤ l →
            Nat.clog 2 (seeds+k*E)+(Nat.clog 2 (Fintype.card src.bins.Bin)+keyWidth q (d+2*src.word))+w+1 ≤ l →
            w+Nat.clog 2 (e.count+1)+1 ≤ l →
            f.size ≤ front.bound k V E w data (Fintype.card src.bins.types) q (lev+1) src.word vol T +
              SelectedNodeCost.backend (Fintype.card src.bins.Bin) ((sitePattern (n := src.word) src.bins).bins)
                q src.word C p F s k V E seeds d l) ∧
          NodeRun.{u,v} (P := P) (bits := bits) src hold hk S' W f := by
  obtain ⟨P₀,cut,front,C,p,F,s,hP,make⟩ := selectedOperands_frames src hm
  refine ⟨P₀,cut,front,C,p,F,s,hP,?_⟩
  intro P bits old lev d k hold floor hd level hk hcut V E V' E' seeds W w S' hs hv he seed
  subst old
  intro vol q data hden fits run fitsV fitsSeed fitsV' fitsE' hword
  let Data := ProductSlots q (lev+2*src.word+1) ⊕ ↥S
  let field := segmentField (factorEnum D) S (lev := lev+2*src.word) rfl
  have hw : W < 2^w := (Nat.le_mul_of_pos_left W hk).trans_lt fits
  obtain ⟨O,native,keySize,oldCost,cost,reads⟩ := make (P := P) (bits := bits) lev d k floor hd level hk (by omega)
    (Data := Data) V E seeds W w field seed hden hw run fitsV fitsSeed (hv ▸ fitsV') (he ▸ fitsE') hword
  obtain ⟨f,hsize,hsem⟩ := node_from_native.{u,v} (P := P) (bits := bits) src hm hk level seed
    hs hv he fits native O keySize oldCost (by
      intro Extra child prep ready cap
      exact reads (fun i => (child i).placed) (fun i => (child i).names.sites) (fun i => (child i).names.cables)
        (fun i => (child i).names.dummy) (fun z => (child z.1).words z.2) prep
        (fun i => (ready i).present) (fun i => (ready i).geometry) cap)
  refine ⟨f,?_,hsem⟩
  intro T l hE hW hD hL hG
  rw [hsize]
  exact cost T l hE hW hD hL hG

end PackedHistoryCircuit.Normalized.SourceTemplate

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenEnrichedNodeEnvelope.lean
section

/-! # Row and word budget for an actual scheduled node

The canonical payload uses three Boolean wires per quaternion position and one
tag per finite catalog element. This gives a fixed linear depth bound on its
width. The circuit cost includes its validity flag and all histogram inputs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourceTemplate

open Crossing Cover Cover.Frame Cover.AddressCircuit Epoch Hecke Packing Shortening Shortening.Adaptive
open Shortening.PublicRelative Shortening.PublicSegments Shortening.PublicDenseReceipt Shortening.PublicParallel
open Shortening.PreparedBins Shortening.StaticRows Shortening.PublicPopulation BankCircuit NamedKernel
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube

universe u v
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m}
    {S : Finset (HyperbolicHost (Cube D))} {h H ν : ℝ} (src : SourceTemplate e h H ν S)

/-- Gates, conjunction, and histogram words of a scheduled combining frame
have one row-volume factor times a fixed power of the logarithmic address
budget. The full named-state receipt is retained for the very same frame. -/
theorem scheduledNode_envelope (hm : 0 < m) :
    ∃ P₀ cut A p : ℕ, 0 < P₀ ∧
      ∀ {P : Type} {bits : P → ℕ} (old lev d k : ℕ) (hold : old=lev+2*src.word)
        (_ : src.floor ≤ lev) (_ : 1 ≤ d) (_ : lev+1=d+2*src.word) (hk : 0<k)
        (_ : cut ≤ old+1) (V E V' E' seeds W w : ℕ) (S' : Finset (HyperbolicHost (Cube D)))
        (_ : S'=src.bins.successorSites src.word e)
        (_ : V'=siteCapacity e (k*V) seeds) (_ : E'=edgeCapacity e (k*E) seeds)
        (_ : ((Cube D → Deck (d+2*src.word)) × src.bins.Bin) ≃ Fin seeds),
        let vol := Fintype.card (Cube D → Deck (lev+1))
        P₀ < 2^w → k*W < 2^w → packRunWidth vol P₀ k W ≤ w →
        k*V ≤ 2^w → seeds ≤ 2^w → V' ≤ 2^w → E' ≤ 2^w →
        Nat.clog 2 (DirectoryCircuit.widthMultiplier e*(k*W)+1) ≤ w →
        ∃ f : Frame ((Fin k × Pins S (old+1) V E w) ⊕ Words (Seed src.bins lev) e.count w)
          (Pins S' (lev+1) V' E' w ⊕ Unit),
          (∀ T, k*V ≤ T → k*E ≤ T → w ≤ Nat.clog 2 (T+1) →
            f.size+(2*k+4)+Fintype.card (Words (Seed src.bins lev) e.count w) ≤
              (k*V+2*(k*E)+k*(vol+1)+seeds+1)*A*(Nat.clog 2 (T+vol+2)+1)^p) ∧
          NodeRun.{u,v} (P := P) (bits := bits) src hold hk S' W f := by
  obtain ⟨P₀,cut,front,C,p,F,s,hP,make⟩ := scheduledNode_frames.{u,v} src hm
  let q := Fintype.card (Cube D)
  let bins := Fintype.card src.bins.Bin
  let bank := (sitePattern (n := src.word) src.bins).bins
  let G := 90*q+S.card
  obtain ⟨A,z,hcost⟩ := SelectedNodeCost.bound_le front (Fintype.card src.bins.types) bins bank
    e.count q src.word G 1 C p F s
  refine ⟨P₀,cut,A,z,hP,?_⟩
  intro P bits old lev d k hold floor hd level hk hcut V E V' E' seeds W w S' hs hv he seed vol den fits run fitV fitSeed fitV' fitE' hword
  obtain ⟨f,hf,hsem⟩ := make (P := P) (bits := bits) old lev d k hold floor hd level hk hcut
    V E V' E' seeds W w S' hs hv he seed den fits run fitV fitSeed fitV' fitE' hword
  refine ⟨f,?_,hsem⟩
  intro T hV hE hw
  let data := Fintype.card (ProductSlots q (old+1) ⊕ ↥S)
  have payload : data ≤ G*(lev+1+2*src.word+1)^1 := by
    have hr : S.card ≤ S.card*(old+2) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    simp only [data,ProductSlots,StackFrame.Slots,AddressCircuit.width,Fintype.card_sum,
      Fintype.card_prod,Fintype.card_fin,Fintype.card_option,Fintype.card_bool,Fintype.card_coe,G,pow_one]
    rw [show lev+1+2*src.word+1 = old+2 by omega]
    nlinarith only [hr]
  have hseed : Fintype.card (Seed src.bins lev) = seeds := by
    simpa only [Fintype.card_fin] using Fintype.card_congr ((seedLevel level).trans seed)
  have hvol : seeds = vol*bins := by simpa only [Seed,Fintype.card_prod] using hseed.symm
  have hwords : Fintype.card (Words (Seed src.bins lev) e.count w) = seeds*e.count*w := by
    simp only [Words,Fintype.card_prod,Fintype.card_fin,hseed,Nat.mul_assoc]
  obtain ⟨l,hd',hkey,hterms,hh⟩ := hcost k V E w data lev d vol T seeds hV hE hw
    (depth_le_clog_tiles (Cube D) (lev+1)) level payload hvol
  rw [hwords]
  exact (Nat.add_le_add_right (Nat.add_le_add_right (hf T l hE hw hd' hkey hterms) _) _).trans hh

end PackedHistoryCircuit.Normalized.SourceTemplate

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenEnrichedNamedPath.lean
section

/-!
# The assigned state and physical kernel family of a finite prepared path

Every level stores its actual occupied table, sparse directory and local
geometric invariant. The histogram pins of the normalized history are
identified with the concrete seed, term and bit triple of each physical node.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath

open Crossing Cover Cover.Frame Epoch Epoch.Round Shortening Shortening.Adaptive Packing Physical
open Shortening.PublicRelative Shortening.PreparedBins NamedKernel
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u v
variable {D m b k : ℕ} [NeZero D] {K : Type u} [Field K] {P : Type} {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} (p : SourcePath b e h H ν) (last high : ℕ) (V E : ℕ → ℕ) (w : ℕ)

/-- Actual occupied public rows at each path level, with one shared word width. -/
noncomputable abbrev StatePins (j : ℕ) := Pins (p.catalog j) (p.asPath.depth last high j+1) (V j) (E j) w

/-- A named physical pack carrying its whole assigned state and any retained local payload. -/
noncomputable abbrev NamedAt (P : Type) (bits : P → ℕ) (k : ℕ) (Extra : ℕ → Type v) (j : ℕ) :=
  NamedState.At (D := D) (K := K) (lev := p.asPath.depth last high) (V := V) (E := E)
    (W := p.StatePins last high V E w) (Extra := Extra) (k := k) (bits := bits) j

variable [Fintype P] {Extra : ℕ → Type v} (cap : ℕ → ℕ)

/-- Admissibility of the literal named input, with expanded records for the
next count bound. The parameter allows further invariants on the actual
payload and full assigned pin vector. -/
structure NamedGood
    (keep : ∀ j, p.NamedAt last high V E w P bits k Extra j → Prop)
    (j : ℕ) (x : p.NamedAt last high V E w P bits k Extra j) : Prop where
  /-- The selected physical node's sites, charged segments and true midpoints. -/
  placed : Catalog.PlacedAt (p.catalog j) h x.placed
  /-- The stored bits encode the named directory, including cable occupancy. -/
  reads : x.names.Reads (p.catalog j) (segmentField (factorEnum D) (p.catalog j) rfl) x.words
  /-- The current layer's per-tile bound pays for all cable widths. -/
  expanded : ∃ r, RecordsWithin x.placed r true (cap j)
  /-- Further facts retained about this particular assigned state. -/
  retained : keep j x

/-- A native frame using ordinary seed/term/bit triples before reindexing
to the normalized program's histogram pins. -/
noncomputable abbrev Node (k : ℕ) (i : Fin b) :=
  Frame ((Fin k × p.StatePins last high V E w i.val) ⊕
    Shortening.PublicDenseReceipt.Words (Shortening.PublicDenseReceipt.Seed (p.pattern i).bins (p.asPath.depth last high (i.val+1))) e.count w)
    (p.StatePins last high V E w (i.val+1) ⊕ Unit)

/-- The single physical node family assembled using the canonical history pins. -/
noncomputable def namedKernels (nodes : ∀ i : Fin b, p.Node last high V E w k i) :
    Steps k b (p.StatePins last high V E w)
      (Pin (Cube D) (fun i => (p.pattern i).bins.Bin) (p.asPath.depth last high) e.count (fun _ => w)) :=
  fun j hj => scheduled (nodes ⟨j,hj⟩) (pinEquiv (I := Cube D) (B := fun i => (p.pattern i).bins.Bin) (depth := p.asPath.depth last high) (e := e) (fun _ => w) ⟨j,hj⟩) id

omit [Fintype P] in
/-- Reindexing a physical node to the public history preserves its entire gate count. -/
theorem namedKernels_size (nodes : ∀ i : Fin b, p.Node last high V E w k i) (i : Fin b) :
    (p.namedKernels last high V E w nodes i.val i.isLt).size = (nodes i).size := scheduled_size ..

end PackedHistoryCircuit.Normalized.SourcePath

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenEnrichedPathFrames.lean
section

/-! # Selecting the actual frame family of a prepared shortening path

The finite source path fixes its denominators, decoding cutoffs and a common
cost coefficient and exponent. Once the scheduled public rectangles and word
width satisfy their arithmetic ranges, each stage has one named frame. The
frame is selected before any child assignment or histogram word is given.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath

open Crossing Cover Cover.Frame Cover.AddressCircuit Epoch Hecke Packing Shortening Shortening.Adaptive
open Shortening.PublicRelative Shortening.PublicSegments Shortening.PublicDenseReceipt Shortening.PublicParallel
open Shortening.PreparedBins Shortening.StaticRows BankCircuit NamedKernel
open scoped Classical BorderVNP.Epoch.Cube

universe u v
variable {D m b : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m}
    {h H ν : ℝ} (p : SourcePath b e h H ν)

/-- The seed directory at a scheduled node contains all absolute tile and
relative bin pairs. -/
noncomputable def stageSeeds (last high : ℕ) (i : Fin b) : ℕ :=
  Fintype.card (Seed (p.pattern i).bins (p.asPath.depth last high (i.val+1)))

/-- The public depth and integer range conditions of one scheduled physical
node, including the exact next rectangle allocated for its full seed list. -/
structure NodeRange (last high k : ℕ) (V E : ℕ → ℕ) (W : Fin b → ℕ) (w : ℕ)
    (i : Fin b) (den cut : ℕ) : Prop where
  /-- The positive auxiliary depth used by the prepared motion. -/
  depth : ∃ d, 1 ≤ d ∧ p.asPath.depth last high (i.val+1)+1 = d+2*(p.pattern i).word
  /-- The input pack meets the geometric floor of its preparation. -/
  floor : (p.pattern i).floor ≤ p.asPath.depth last high (i.val+1)
  /-- The deep input address meets the decoder cutoff. -/
  cutoff : cut ≤ p.asPath.depth last high i.val+1
  /-- Site identifiers of the saved successor. -/
  sites : V (i.val+1) = siteCapacity e (k*V i.val) (p.stageSeeds last high i)
  /-- Cable identifiers of the saved successor. -/
  cables : E (i.val+1) = edgeCapacity e (k*E i.val) (p.stageSeeds last high i)
  /-- The finite candidate denominator, input width and selector score fit. -/
  counts : den < 2^w ∧ k*W i < 2^w ∧
    packRunWidth (Fintype.card (Cube D → Deck (p.asPath.depth last high (i.val+1)+1))) den k (W i) ≤ w
  /-- Both public rectangles, the seed list and the multiplied cable population fit. -/
  pointers : k*V i.val ≤ 2^w ∧ p.stageSeeds last high i ≤ 2^w ∧ V (i.val+1) ≤ 2^w ∧ E (i.val+1) ≤ 2^w ∧
    Nat.clog 2 (DirectoryCircuit.widthMultiplier e*(k*W i)+1) ≤ w

/-- The envelope used for one complete node, including the child validity
conjunction and all guessed histogram words. -/
noncomputable def nodeRows (last high k : ℕ) (V E : ℕ → ℕ) (i : Fin b) : ℕ :=
  k*V i.val + 2*(k*E i.val) +
    k*(Fintype.card (Cube D → Deck (p.asPath.depth last high (i.val+1)+1))+1) + p.stageSeeds last high i+1

/-- Compile every stage of a finite source path once on its named public pins.
All compiler thresholds precede the varying cover level and the actual table
capacities. Each compiled frame has both the measured source semantics and
the common polylogarithmic gate-and-word envelope. -/
theorem pathNode_frames (hm : 0 < m) :
    ∃ (den cut : Fin b → ℕ) (A z : ℕ), (∀ i, 0 < den i) ∧
      ∀ {P : Type} {bits : P → ℕ} (last high k : ℕ) (hk : 0 < k)
        (V E : ℕ → ℕ) (W : Fin b → ℕ) (w : ℕ),
        (∀ i, p.NodeRange last high k V E W w i (den i) (cut i)) →
        ∃ nodes : ∀ i : Fin b, p.Node last high V E w k i,
          (∀ i, SourceTemplate.NodeRun.{u,v} (P := Port k P i.val) (bits := width bits k i.val)
            (p.pattern i) (p.stepDepth last high i) hk (p.catalog (i.val+1)) (W i) (nodes i)) ∧
          ∀ i T, k*V i.val ≤ T → k*E i.val ≤ T → w ≤ Nat.clog 2 (T+1) →
            let vol := Fintype.card (Cube D → Deck (p.asPath.depth last high (i.val+1)+1))
            (nodes i).size + (2*k+4) + Fintype.card (Words (Seed (p.pattern i).bins
              (p.asPath.depth last high (i.val+1))) e.count w) ≤
              p.nodeRows last high k V E i * A * (Nat.clog 2 (T+vol+2)+1)^z := by
  choose den cut C e' hden make using fun i : Fin b => SourceTemplate.scheduledNode_envelope.{u,v} (p.pattern i) hm
  let A := Finset.univ.sup C
  let z := Finset.univ.sup e'
  refine ⟨den,cut,A,z,hden,?_⟩
  intro P bits last high k hk V E W w ranges
  let level := p.asPath.depth last high
  have one (i : Fin b) : ∃ f : p.Node last high V E w k i,
      SourceTemplate.NodeRun.{u,v} (P := Port k P i.val) (bits := width bits k i.val)
        (p.pattern i) (p.stepDepth last high i) hk (p.catalog (i.val+1)) (W i) f ∧
      ∀ T, k*V i.val ≤ T → k*E i.val ≤ T → w ≤ Nat.clog 2 (T+1) →
        let vol := Fintype.card (Cube D → Deck (level (i.val+1)+1))
        f.size+(2*k+4)+Fintype.card (Words (Seed (p.pattern i).bins (level (i.val+1))) e.count w) ≤
          p.nodeRows last high k V E i*A*(Nat.clog 2 (T+vol+2)+1)^z := by
    have r := ranges i
    obtain ⟨d,hd,hl⟩ := r.depth
    let seed := (seedLevel (A := (p.pattern i).bins.Bin) hl).symm.trans
      (Fintype.equivFin (Seed (p.pattern i).bins (level (i.val+1))))
    obtain ⟨dencap,total,score⟩ := r.counts
    obtain ⟨sites,seedcap,outSites,outEdges,charge⟩ := r.pointers
    obtain ⟨f,hcost,hsem⟩ := make i (P := Port k P i.val) (bits := width bits k i.val)
      (level i.val) (level (i.val+1)) d k (p.stepDepth last high i) r.floor hd hl hk r.cutoff
      (V i.val) (E i.val) (V (i.val+1)) (E (i.val+1)) (p.stageSeeds last high i) (W i) w
      (p.catalog (i.val+1)) (p.next i) r.sites r.cables seed dencap total score sites seedcap outSites outEdges charge
    refine ⟨f,hsem,?_⟩
    intro T hV hE hw vol
    have hc : C i ≤ A := Finset.le_sup (Finset.mem_univ i)
    have he : e' i ≤ z := Finset.le_sup (Finset.mem_univ i)
    apply (hcost T hV hE hw).trans
    exact Nat.mul_le_mul (Nat.mul_le_mul_left (p.nodeRows last high k V E i) hc)
      (Nat.pow_le_pow_right (Nat.succ_pos _) he)
  choose nodes semantics costs using one
  exact ⟨nodes,semantics,costs⟩

end PackedHistoryCircuit.Normalized.SourcePath

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenEnrichedNamedProgram.lean
section

/-!
# A normalized program of the literal named physical node circuits

The motion and stage of each admissible child tuple are taken from its own
physical node execution. Guessing any valid histogram saves the actual
output pins and sparse rows, and the resulting state is admissible at the
next source level. The guard accepts exactly the normalized history codec.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath

open Crossing Cover Cover.Frame Epoch Epoch.Round Shortening Shortening.Adaptive Packing Physical
open Shortening.PublicRelative Shortening.PreparedBins Shortening.PublicParallel Shortening.StaticRows NamedKernel
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u v
variable {D m b k : ℕ} [NeZero D] {K : Type u} [Field K] {P : Type} [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} (p : SourcePath b e h H ν) (last high : ℕ)
    (V E : ℕ → ℕ) (w : ℕ) (cap : ℕ → ℕ) {Extra : ℕ → Type v}
    (keep : ∀ j, p.NamedAt last high V E w P bits k Extra j → Prop) (hk : 0<k)

/-- Actual geometric projection of the admissible named state. -/
noncomputable abbrev namedView (j : ℕ) (x : (NamedState.Admissible (p.NamedGood last high V E w cap keep) j)) := x.val.placed

/-- Every input cable uses its actual sparse name within its child rectangle. -/
noncomputable abbrev childSlots (i : Fin b) (c : Fin k → (NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val)) : CableSlots (raw fun j => (c j).val.placed) :=
  ⟨k*E i.val,parallelName fun j => (c j).val.names.cables⟩


set_option genInjectivity false in
/-- The complete named program and its selected, measured, circuit-correct
stages. The original sparse input and destination rows remain explicit. -/
structure NamedRun (nodes : ∀ i : Fin b, p.Node last high V E w k i) where
  /-- The normalized physical history on its actual admissible named arrays. -/
  program : Normalized.Program (A := NamedState.Admissible (p.NamedGood last high V E w cap keep))
    (depth := p.asPath.depth last high) (B := fun i => (p.pattern i).bins.Bin) e (p.namedView last high V E w cap keep)
  /-- Every attained count fits the public histogram width. -/
  fits : program.Fits (fun _ => w)
  /-- The real shared node circuit enforces the exact histogram encoder. -/
  correct : LocalCorrect (program.codec fits) (NamedState.represents (good := p.NamedGood last high V E w cap keep)) (p.namedKernels last high V E w nodes)
  /-- The selected labels and motions from the actual child words. -/
  selected : ∀ (i : Fin b) (c : Fin k → (NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val)),
    (p.pattern i).SelectionAt (p.stepDepth last high i) (fun j => (c j).val.placed) hk
  /-- The physical stage is the one installed on these words and input names. -/
  installed : ∀ (i : Fin b) (c : Fin k → NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val), p.InstalledStage last high (p.namedView last high V E w cap keep) hk i c (selected i c) (p.childSlots last high V E w cap keep i c) (program.stage i c)
  /-- Actual sparse destination rows used on each history. -/
  directory : ∀ (i : Fin b) (c : Fin k → NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val) (q : (program.stage i c).Index e),
    Directory ((program.stage i c).result e q) (V (i.val+1)) (E (i.val+1))
  /-- The seed rectangle of the actual public compiler. -/
  seedCount : Fin b → ℕ
  /-- Static seed numbering shared by the population pass, output site names and output cables. -/
  seedCode : ∀ i : Fin b, Shortening.PublicDenseReceipt.Seed (p.pattern i).bins
    (p.asPath.depth last high (i.val+1)) ≃ Fin (seedCount i)
  /-- The old-only intermediate frame of the very same selected node. -/
  operands : ∀ i : Fin b, Shortening.PublicDenseReceipt.Operands (Fin k × p.StatePins last high V E w i.val)
    (Shortening.PublicDenseReceipt.Seed (p.pattern i).bins (p.asPath.depth last high (i.val+1))) D (k*E i.val) w
  /-- The actual bin key is a deck address followed by the fixed relative bin tag. -/
  keyBits : ∀ i, (operands i).keyBits = Shortening.PublicDenseReceipt.operandBits D (p.pattern i).bins.Bin
    (p.asPath.depth last high (i.val+1))
  /-- All gates of the old-only operand table are covered by this actual geometry pass. -/
  operand_size : ∀ i, (operands i).frame.size ≤ (nodes i).size
  /-- The complete table computed from the assigned child words describes this chosen stage. -/
  operand_read : ∀ (i : Fin b) (c : Fin k → NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val),
    (operands i).OnStage e (program.stage i c) (parallelName fun j => (c j).val.names.sites)
      (parallelName fun j => (c j).val.names.cables) (seedCode i) (fun z => (c z.1).val.words z.2)
  /-- Both site and cable numbers use the source table's own fixed seed ordering. -/
  numbered : ∀ (i : Fin b) (c : Fin k → NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val) hist,
    (∀ v, ((directory i c hist).sites v).val = (siteRows e (program.stage i c).input
      (parallelName fun j => (c j).val.names.sites) (seedCode i).toEmbedding v).val) ∧
    ∀ z, ((directory i c hist).cables z).val = (program.stage i c).cableNumber e (seedCode i).toEmbedding hist z
  /-- The stored network is the exact dense reindexing at its assigned rows. -/
  stored : ∀ (i : Fin b) (c : Fin k → NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val) (q : (program.stage i c).Index e), (program.advance i c q).val.placed = ((program.stage i c).result e q).dense (directory i c q).cables

  /-- The actual saved state carries the very same sparse site and cable directory. -/
  saved_names : ∀ (i : Fin b) (c : Fin k → NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val) (q : (program.stage i c).Index e),
    HEq (program.advance i c q).val.names (directory i c q).dense

variable {p last high V E w cap keep hk} in
/-- The actual source order numbers both output rectangles throughout all accepted branches. -/
theorem NamedRun.fixed_directory_numbers {nodes : ∀ i : Fin b, p.Node last high V E w k i}
    (r : p.NamedRun last high V E w cap keep hk nodes) (i : Fin b) :
    ∃ seeds : ℕ, ∃ seed : Shortening.PublicDenseReceipt.Seed (p.pattern i).bins (p.asPath.depth last high (i.val+1)) ≃ Fin seeds,
      ∀ (c : Fin k → NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val) hist,
        (∀ v, ((r.directory i c hist).sites v).val = (siteRows e (r.program.stage i c).input
          (parallelName fun j => (c j).val.names.sites) seed.toEmbedding v).val) ∧
        ∀ z, ((r.directory i c hist).cables z).val = (r.program.stage i c).cableNumber e seed.toEmbedding hist z :=
  ⟨r.seedCount i,r.seedCode i,r.numbered i⟩

variable {p last high V E w cap keep hk} in
/-- The fixed site ordering of all physical branch successors. -/
theorem NamedRun.fixed_site_numbers {nodes : ∀ i : Fin b, p.Node last high V E w k i}
    (r : p.NamedRun last high V E w cap keep hk nodes) (i : Fin b) :
    ∃ seeds : ℕ, ∃ seed : Shortening.PublicDenseReceipt.Seed (p.pattern i).bins (p.asPath.depth last high (i.val+1)) ≃ Fin seeds,
      ∀ (c : Fin k → NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val) hist v,
        ((r.directory i c hist).sites v).val = (siteRows e (r.program.stage i c).input
          (parallelName fun j => (c j).val.names.sites) seed.toEmbedding v).val := by
  obtain ⟨n,seed,names⟩ := r.fixed_directory_numbers i
  exact ⟨n,seed,fun c hist => (names c hist).1⟩

variable {p last high V E w cap keep hk} in
/-- Specialize the one fixed stage-wide seed ordering to the chosen child words. -/
theorem NamedRun.site_numbers {nodes : ∀ i : Fin b, p.Node last high V E w k i}
    (r : p.NamedRun last high V E w cap keep hk nodes) (i : Fin b)
    (c : Fin k → NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val) :
    ∃ seeds : ℕ, ∃ seed : Shortening.PublicDenseReceipt.Seed (p.pattern i).bins (p.asPath.depth last high (i.val+1)) ≃ Fin seeds,
      ∀ hist v, ((r.directory i c hist).sites v).val = (siteRows e (r.program.stage i c).input
        (parallelName fun j => (c j).val.names.sites) seed.toEmbedding v).val := by
  obtain ⟨seeds,seed,hs⟩ := r.fixed_site_numbers i
  exact ⟨seeds,seed,hs c⟩

/-- Each retained old site occupies its original within-copy sparse row. -/
theorem NamedRun.retained_sites {nodes : ∀ i : Fin b, p.Node last high V E w k i}
    (r : p.NamedRun last high V E w cap keep hk nodes) (i : Fin b)
    (c : Fin k → NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val)
    (q : (r.program.stage i c).Index e) (v : (raw fun j => (c j).val.placed).layout.Site) :
    ((r.directory i c q).sites (.inl v)).val = ((parallelName fun j => (c j).val.names.sites) v).val := by
  obtain ⟨_,_,names⟩ := r.site_numbers i c
  exact names q (.inl v)

/-- The exact destination names consumed by quantitative geometry and record replay. -/
noncomputable def NamedRun.saveNames {nodes : ∀ i : Fin b, p.Node last high V E w k i}
    (r : p.NamedRun last high V E w cap keep hk nodes) : r.program.SaveNames where
  capacity := fun i _ _ => E (i.val+1)
  number := fun i c q => (r.directory i c q).cables
  stored := r.stored

/-- Any extra payload invariant can be extended on the exact serialized bits
of an attained node. The common geometric, record and directory invariants
are discharged by the physical kernel itself. -/
def RetainsNamed : Prop :=
  ∀ (i : Fin b) (c : Fin k → (NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val))
    (sel : (p.pattern i).SelectionAt (p.stepDepth last high i) (fun j => (c j).val.placed) hk)
    (s : Stage m (p.pattern i).bins.Bin (p.asPath.depth last high (i.val+1)) (fun j => (c j).val.placed)),
    p.InstalledStage last high (p.namedView last high V E w cap keep) hk i c sel (p.childSlots last high V E w cap keep i c) s →
    ∀ (q : s.Index e) (dir : Directory (s.result e q) (V (i.val+1)) (E (i.val+1)))
      (z : p.StatePins last high V E w (i.val+1) → Bool),
      dir.dense.Reads (p.catalog (i.val+1)) (segmentField (factorEnum D) (p.catalog (i.val+1)) rfl) z →
      ∃ x : Extra (i.val+1), keep (i.val+1) ⟨(s.result e q).dense dir.cables,dir.dense,z,x⟩

/-- No further payload invariant is required for the physical geometric
state and its actual words. -/
theorem retains_unit : p.RetainsNamed (P := P) (bits := bits) (Extra := fun _ => Unit) last high V E w cap
    (fun _ _ => True) hk := fun _ _ _ _ _ _ _ _ _ => ⟨(),trivial⟩

set_option maxHeartbeats 800000 in
/-- Assemble the very node frames selected by the source path into an actual
named adaptive program. Choices can depend on all child bits, and the
stage, guard, saved directory and geometry continue to share one witness. -/
theorem namedRun_of_nodes (nodes : ∀ i : Fin b, p.Node last high V E w k i) (widthCap : Fin b → ℕ)
    (run : ∀ i : Fin b, SourceTemplate.NodeRun.{u,v} (P := Port k P i.val) (bits := width bits k i.val)
      (p.pattern i) (p.stepDepth last high i) hk (p.catalog (i.val+1)) (widthCap i) (nodes i))
    (widths : ∀ i : Fin b, Fintype.card (Cube D → Deck (p.asPath.depth last high i.val+1))*cap i.val ≤ widthCap i)
    (growth : ∀ i : Fin b, (p.pattern i).record*k*cap i.val ≤ cap (i.val+1))
    (retain : p.RetainsNamed last high V E w cap keep hk) :
    Nonempty (p.NamedRun last high V E w cap keep hk nodes) := by
  let inputs := fun (i : Fin b) (c : Fin k → (NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val)) => fun j => (c j).val
  choose seedCounts seedCodes operand keySize operandCost applyNode using run
  have execute (i : Fin b) (c : Fin k → (NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val)) := applyNode i (inputs i c)
    (fun j => (c j).property.placed) (fun j => (c j).property.reads) (fun j => by
      obtain ⟨data,within⟩ := (c j).property.expanded
      exact (widths_of_recordsWithin _ data within).trans (widths i))
  choose select stage names receipt siteIDs cableIDs operandRead room guard output using execute
  let kernel := p.namedKernels last high V E w nodes
  let oldWords (i : Fin b) (c : Fin k → (NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val)) :=
    fun z : Fin k × p.StatePins last high V E w i.val => (c z.1).val.words z.2
  let savedWords (i : Fin b) (c : Fin k → (NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val)) (q : (stage i c).Index e) :=
    (kernel i.val i.isLt).eval (Sum.elim (oldWords i c) (NamedState.guess (w := fun _ => w) e stage room i c q)) ∘ Sum.inl
  have installed (i : Fin b) (c : Fin k → (NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val)) :=
    p.installed_of_receipt last high (p.namedView last high V E w cap keep) hk i c (select i c) (p.childSlots last high V E w cap keep i c) (stage i c) (receipt i c)
  have readback (i : Fin b) (c : Fin k → (NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val)) (q : (stage i c).Index e) :
      (names i c q).dense.Reads (p.catalog (i.val+1)) (segmentField (factorEnum D) (p.catalog (i.val+1)) rfl)
        (savedWords i c q) := by
    let g := NamedState.guess (w := fun _ => w) e stage room i c q
    let pin := pinEquiv (I := Cube D) (B := fun i => (p.pattern i).bins.Bin)
      (depth := p.asPath.depth last high) (e := e) (fun _ => w) i
    have hword : g ∘ pin = NamedReceipt.word (stage i c) (room i c) q := word_at_pin (B := fun i => (p.pattern i).bins.Bin) (lev := p.asPath.depth last high) (w := fun _ => w) i (stage i c) (room i c) q
    have heval := scheduled_eval (nodes i) pin id (oldWords i c) g
    rw [hword] at heval
    have hbits : savedWords i c q = (nodes i).eval (Sum.elim (oldWords i c) (NamedReceipt.word (stage i c) (room i c) q)) ∘ Sum.inl :=
      funext fun j => congrFun heval (.inl j)
    rw [hbits]
    exact output i c q
  have payloadChoice (i : Fin b) (c : Fin k → (NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val)) (q : (stage i c).Index e) := retain i c (select i c) (stage i c)
    (installed i c) q (names i c q) (savedWords i c q) (readback i c q)
  choose extra metadata using payloadChoice
  have closed (i : Fin b) (c : Fin k → (NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val)) (q : (stage i c).Index e) :
      p.NamedGood last high V E w cap keep (i.val+1) (NamedState.save e stage room kernel names extra i c q) := by
    obtain ⟨data,hr⟩ := (stage i c).namedSave_records e q (names i c q) (installed i c).records true (cap i.val)
      (fun j => (c j).property.expanded)
    refine ⟨(installed i c).saved q _ (names i c q).cables,readback i c q,⟨data,?_⟩,metadata i c q⟩
    intro t
    have hi : portFintype (k := k) (P := P) (b := i.val+1) = instFintypeProd (Fin k) (Port k P i.val) :=
      Subsingleton.elim _ _
    change 1 + @localRecords D _ portFintype _ _ _ _ _ _ ≤ _
    rw [hi]
    exact (hr t).trans (growth i)
  let F := NamedState.program e stage room kernel names extra closed
  have guards (i : Fin b) (c : Fin k → (NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val))
      (g : Pin (Cube D) (fun i => (p.pattern i).bins.Bin) (p.asPath.depth last high) e.count (fun _ => w) i.val → Bool) :
      (kernel i.val i.isLt).eval (Sum.elim (oldWords i c) g) (.inr ()) = true ↔
        BankCircuit.Accepted e (stage i c).matched (fields (e := e) (fun _ => w) i g) := by
    let pin := pinEquiv (I := Cube D) (B := fun i => (p.pattern i).bins.Bin)
      (depth := p.asPath.depth last high) (e := e) (fun _ => w) i
    have hflag := congrFun (scheduled_eval (nodes i) pin id (oldWords i c) g) (.inr ())
    change (scheduled (nodes i) pin id).eval (Sum.elim (oldWords i c) g) (.inr ()) = true ↔ _
    rw [hflag]
    exact guard i c (g ∘ pin)
  exact ⟨⟨F,NamedState.fits e stage room kernel names extra closed,
    NamedState.correct e stage room kernel names extra closed guards,select,installed,names,seedCounts,seedCodes,operand,keySize,operandCost,operandRead,(fun i c q => ⟨siteIDs i c q,cableIDs i c q⟩),fun _ _ _ => rfl,fun _ _ _ => HEq.rfl⟩⟩

end PackedHistoryCircuit.Normalized.SourcePath

end BorderVNP
end Computability
end OAI

end
