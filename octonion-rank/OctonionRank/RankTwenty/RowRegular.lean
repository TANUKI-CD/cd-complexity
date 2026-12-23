module

public import OctonionRank.RankTwenty.RowVolume

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter Hilbert.System Matrix
namespace Triality
variable {X ι : Type*} {B : Cone F Γ X σ} {o : X} {g h d : Γ}
  {A D : Three → Vec 8 F} {W : Space F} {L M : Map8 F} {H : Pack F E}
  {p q r : Row F} {l m n : Form F} {u v w : Vec 3 F} {a b c : Factors F} {T S : Maps F}

variable {A C : X → Three → Vec 8 F} {Y : X → Space F} {m : Three → Γ}
  {p q r : X → Row F} {k : Γ}

theorem regular_bracket {a b c : X → Vec 3 F}
    (ha : ∀ i, Reg B o (g-total m+m i) (fun t => a t i))
    (hb : ∀ i, Reg B o (h-total m+m i) (fun t => b t i))
    (hc : ∀ i, Reg B o (k-total m+m i) (fun t => c t i)) :
    Reg B o (g+h+k-(total m+total m)) (fun t => bracket (a t) (b t) (c t)) := by
  have he (i j l : Three) (hi : m i+m j+m l = total m) :
      Reg B o (g+h+k-(total m+total m))
        (fun t => (a t i*b t j-a t j*b t i)*c t l) := by
    have hh := (ha j).mul (hb i)
    rw [show g-total m+m j+(h-total m+m i) = g-total m+m i+(h-total m+m j) by abel] at hh
    have hs := (((ha i).mul (hb j)).sub hh).mul (hc l)
    rw [show g-total m+m i+(h-total m+m j)+(k-total m+m l)=
      g+h+k-(total m+total m) by
      calc
        _ = g+h+k-(total m+total m+total m)+(m i+m j+m l) := by abel
        _ = _ := by rw [hi]; abel] at hs
    exact hs
  simp only [bracket_def]
  exact ((he 1 2 0 (cyclic_total m 0)).add (he 2 0 1 (cyclic_total m 1))).add (he 0 1 2 rfl)

theorem Adapted.volume (hA : Adapted B o Y A m) (hp : p ∈ fibers B (allMaps F A) o g)
    (hq : q ∈ fibers B (allMaps F A) o h) (hr : r ∈ fibers B (allMaps F A) o k) :
    Reg B o (g+h+k-(total m+total m)) (fun t => volume₃ (A t) (p t) (q t) (r t)) := by
  obtain ⟨C,hc,ht⟩ := hA.adapt
  have hs {Z : X → Row F} {s : Γ} (hZ : Z ∈ fibers B (allMaps F A) o s) (i : Three) :
      Reg B o (s-total m+m i) (fun t => values (C t) (Z t) i) := by
    have he : (fun y => C y i) ∈ fibers B Y o (m i) := by
      refine ⟨hc i,?_⟩
      filter_upwards [hA.basis,ht] with y hy hy'
      exact (hy.1.move hy').mem i
    rw [add_comm]
    apply (RegV.scalar.mp (hA.from_section hZ he)).congr
    filter_upwards [hA.basis,ht,hZ.2] with y hy hy' hZ'
    have hl := hy'.independent hy.1.independent
    rw [values_unpack hl]
    exact (hy.1.swap hy.2 hZ' hy' (dual_of hl) _ ((hy.1.move hy').mem _)).symm
  apply (regular_bracket (hs hp) (hs hq) (hs hr)).congr
  filter_upwards [hA.basis,ht,hp.2,hq.2,hr.2] with t hy he hx hq hr
  exact volume_triangle hy.1.independent he hx hq hr

end Triality

end
end OctonionRank.RankTwenty.Hilbert
