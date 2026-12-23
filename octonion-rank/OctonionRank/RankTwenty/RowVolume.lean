module

public import OctonionRank.RankTwenty.MapValues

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

def bracket (u v w : Vec 3 F) := (u ⨯₃ v) ⬝ᵥ w

theorem bracket_def (u v w : Vec 3 F) : bracket u v w =
    (u 1*v 2-u 2*v 1)*w 0+(u 2*v 0-u 0*v 2)*w 1+(u 0*v 1-u 1*v 0)*w 2 := by
  rw [bracket,Matrix.vec3_dotProduct]
  simp [cross_apply]

theorem bracket_pack (A : Three → Vec 8 F) (l m n : Form F) :
    bracket (l ∘ A) (m ∘ A) (n ∘ A) = pack A n l m := by
  rw [pack_apply,assembly,bracket_def]
  simp only [Function.comp_apply,smul_eq_mul]

theorem bracket_swap (u v w : Vec 3 F) : bracket v u w = -bracket u v w := by
  simp only [bracket_def]
  ring

theorem bracket_rot (u v w : Vec 3 F) : bracket u v w = bracket v w u := by
  simp only [bracket_def]
  ring

def volume₃ (A : Three → Vec 8 F) (p q r : Row F) :=
  bracket (values A p) (values A q) (values A r)

theorem volume_pack (ha : LinearIndependent F A) (l m n : Form F) :
    volume₃ A (pack A l) (pack A m) (pack A n) = pack A n l m := by
  rw [volume₃,values_pack ha,values_pack ha,values_pack ha,bracket_pack]

theorem volume_triangle (ha : LinearIndependent F A) (h : Triangular F steps A D)
    (hp : p ∈ collection F A) (hq : q ∈ collection F A) (hr : r ∈ collection F A) :
    volume₃ D p q r = volume₃ A p q r := by
  have hd := h.independent ha
  obtain ⟨l,rfl⟩ := show p ∈ (pack A).range from (collection_eq_range ha).le hp
  obtain ⟨m,rfl⟩ := show q ∈ (pack A).range from (collection_eq_range ha).le hq
  obtain ⟨n,rfl⟩ := show r ∈ (pack A).range from (collection_eq_range ha).le hr
  rw [volume_pack ha,← pack_triangle h l,← pack_triangle h m,← pack_triangle h n,
    volume_pack hd]

end Triality

end
end OctonionRank.RankTwenty.Hilbert
