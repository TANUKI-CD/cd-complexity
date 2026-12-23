module

public import OctonionRank.RankTwenty.SpinBase

@[expose] public section


namespace OctonionRank.RankTwenty.Initial
open Numerical Hilbert
noncomputable section

variable {R : Type*} [CommRing R] {I J : Ideal R} {a b c d : R} {m n k : ℕ}

variable {x z u v w t e : Rˣ} {X Z U V W D : Grade I}

def varRest (x z u v w t : Rˣ) :=
  loss (t*(u/x)) * loss (t*(v/x)) *
  triple (t*(u*u/z)) (t*(v*v/z)) (t*(w*w/z)) *
  triple (t*(x/u)) (t*(x/v)) (t*(x/w)) *
  triple (t*(x*z/u)) (t*(x*z/v)) (t*(x*z/w)) ^ 8

theorem varProduct_eq (x z u v w t : Rˣ) :
    varProduct x z u v w t = varRest x z u v w t * loss (t*(w/x)) := by
  unfold varProduct varRest triple
  ac_rfl

theorem mod_t (h : loss u ∈ J) (t : Rˣ) :
    Ideal.Quotient.mk J (loss (t*u)) = Ideal.Quotient.mk J (loss t) := by
  apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
  convert J.mul_mem_left (t:R) h using 1
  simp only [loss,Units.val_mul]
  ring

theorem mod_rest (hd : u*v*w = x*z)
    (hx : loss x ∈ J) (hz : loss z ∈ J) (hu : loss u ∈ J) (hv : loss v ∈ J) (t : Rˣ) :
    varRest x z u v w t - loss t^32 ∈ J := by
  have hw := last_mem hd hx hz hu hv
  have h := loss_mem_mul hx hz
  apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp
  simp only [varRest,triple,map_mul,map_pow,
    mod_t (loss_mem_div hu hx),mod_t (loss_mem_div hv hx),
    mod_t (loss_mem_div (loss_mem_mul hu hu) hz),
    mod_t (loss_mem_div (loss_mem_mul hv hv) hz),
    mod_t (loss_mem_div (loss_mem_mul hw hw) hz),
    mod_t (loss_mem_div hx hu),mod_t (loss_mem_div hx hv),mod_t (loss_mem_div hx hw),
    mod_t (loss_mem_div h hu),mod_t (loss_mem_div h hv),mod_t (loss_mem_div h hw)]
  ring

theorem Lines.top_rest [Algebra ℚ R] (f : Lines I x z u v w X Z U V W)
    (hn : ∃ k, I^k = ⊥) (t : Rˣ) :
    topBase (loss x) (loss z) (loss u) (loss v) * varRest x z u v w t =
    topBase (loss x) (loss z) (loss u) (loss v) * loss t^32 := by
  obtain ⟨hx,hz,hu,hv⟩ := base_imem (loss x) (loss z) (loss u) (loss v)
  have h := lines_of_mem f.det f.spin hx hz hu hv
  have hh := power_next h.top_lead.mem (mod_rest f.det hx hz hu hv t)
  rw [show 12+1=(13:ℕ) from rfl, f.base_nil hn,Submodule.mem_bot,mul_sub,sub_eq_zero] at hh
  exact hh

end
end OctonionRank.RankTwenty.Initial
