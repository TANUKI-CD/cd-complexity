-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Mathlib
import OAI.Geometry.HyperbolicGroups.WalkClasses
import OAI.Geometry.HyperbolicGroups.DipoleStepChain

-- OAI/Geometry/HyperbolicGroups/WordDisk.lean
section

namespace OAI

section
section


/-! Algebraic van Kampen existence, with actual words and area-counted local
moves (not a finiteness or isoperimetric assumption). Free cancellation has
zero cost; each orientation of a listed relator disk has cost one. -/
noncomputable section
namespace HyperbolicObstruction.WordPictures

variable {A : Type*}
abbrev Word (A : Type*) := List (A × Bool)

inductive Move (R : Set (Word A)) : Word A → Word A → ℕ → Prop
  | free {u v} : FreeGroup.Red.Step u v → Move R u v 0
  | face (l r w) (h : w ∈ R) : Move R (l ++ w ++ r) (l ++ r) 1
  | reverseFace (l r w) (h : w ∈ R) :
      Move R (l ++ FreeGroup.invRev w ++ r) (l ++ r) 1

inductive Homotopy (R : Set (Word A)) : Word A → Word A → ℕ → Prop
  | refl (w) : Homotopy R w w 0
  | move {u v n} : Move R u v n → Homotopy R u v n
  | symm {u v n} : Homotopy R u v n → Homotopy R v u n
  | trans {u v w m n} : Homotopy R u v m → Homotopy R v w n → Homotopy R u w (m+n)

namespace Move
variable {R : Set (Word A)} {u v : Word A} {n : ℕ}
lemma contextual (h : Move R u v n) (l r : Word A) :
    Move R (l ++ u ++ r) (l ++ v ++ r) n := by
  cases h with
  | free h => exact free (h.append_left.append_right)
  | face l' r' w h => simpa only [List.append_assoc] using face (l++l') (r'++r) w h
  | reverseFace l' r' w h =>
      simpa only [List.append_assoc] using reverseFace (l++l') (r'++r) w h

lemma reverse (h : Move R u v n) : Move R (FreeGroup.invRev u) (FreeGroup.invRev v) n := by
  cases h with
  | free h => exact free h.invRev
  | face l r w h =>
    simpa only [FreeGroup.invRev_append,List.append_assoc] using
      reverseFace (FreeGroup.invRev r) (FreeGroup.invRev l) w h
  | reverseFace l r w h =>
    simpa only [FreeGroup.invRev_append,FreeGroup.invRev_invRev,List.append_assoc] using
      face (FreeGroup.invRev r) (FreeGroup.invRev l) w h
end Move

namespace Homotopy
variable {R : Set (Word A)} {u v w : Word A} {n : ℕ}
lemma contextual (h : Homotopy R u v n) (l r : Word A) :
    Homotopy R (l ++ u ++ r) (l ++ v ++ r) n := by
  induction h with
  | refl => exact refl _
  | move h => exact move (h.contextual l r)
  | symm h ih => exact ih.symm
  | trans h h' ih ih' => exact ih.trans ih'
lemma reverse (h : Homotopy R u v n) :
    Homotopy R (FreeGroup.invRev u) (FreeGroup.invRev v) n := by
  induction h with
  | refl => exact refl _
  | move h => exact move h.reverse
  | symm h ih => exact ih.symm
  | trans h h' ih ih' => exact ih.trans ih'

lemma of_reduction (h : FreeGroup.Red u v) : Homotopy R u v 0 := by
  induction h with
  | refl => exact refl _
  | tail h h' ih => simpa using ih.trans (move (.free h'))

/-- Equality in the free group uses only free folds, not a face relator. -/
lemma free (h : FreeGroup.mk u = FreeGroup.mk v) : Homotopy R u v 0 := by
  obtain ⟨z,hz,hz'⟩ := FreeGroup.Red.exact.mp h
  simpa using (of_reduction hz).trans (of_reduction hz').symm

lemma append {m : ℕ} (h : Homotopy R u v n) (h' : Homotopy R w [] m) :
    Homotopy R (u++w) v (n+m) := by
  have h1 : Homotopy R (u++w) (v++w) n := by
    simpa using h.contextual [] w
  have h2 : Homotopy R (v++w) v m := by
    simpa using h'.contextual v []
  exact h1.trans h2

lemma append_null {v : Word A} {m : ℕ} (h : Homotopy R u [] n)
    (h' : Homotopy R v [] m) : Homotopy R (u++v) [] (n+m) := h.append h'

lemma conjugate (h : Homotopy R u [] n) (q : Word A) :
    Homotopy R (q++u++FreeGroup.invRev q) [] n := by
  have h1 : Homotopy R (q++u++FreeGroup.invRev q) (q++FreeGroup.invRev q) n := by
    simpa using h.contextual q (FreeGroup.invRev q)
  have h2 : Homotopy R (q++FreeGroup.invRev q) [] 0 := free (by
    rw [← FreeGroup.mul_mk,← FreeGroup.inv_mk,← FreeGroup.one_eq_mk,mul_inv_cancel])
  simpa using h1.trans h2
end Homotopy

/-- Freely represented words admitting a finite disk construction. -/
def nullSubgroup (R : Set (Word A)) : Subgroup (FreeGroup A) where
  carrier g := ∃ w, FreeGroup.mk w = g ∧ ∃ n, Homotopy R w [] n
  one_mem' := ⟨[],rfl,0,.refl _⟩
  mul_mem' := by
    rintro _ _ ⟨u,rfl,m,hu⟩ ⟨v,rfl,n,hv⟩
    exact ⟨u++v,rfl,m+n,hu.append_null hv⟩
  inv_mem' := by
    rintro _ ⟨u,rfl,n,hu⟩
    exact ⟨FreeGroup.invRev u,rfl,n,by simpa using hu.reverse⟩

instance (R : Set (Word A)) : (nullSubgroup R).Normal where
  conj_mem := by
    rintro _ ⟨u,rfl,n,hu⟩ g
    obtain ⟨q,rfl⟩ := Quot.exists_rep g
    exact ⟨q++u++FreeGroup.invRev q,rfl,n,hu.conjugate q⟩

lemma relators_in_null (R : Set (Word A)) : FreeGroup.mk '' R ⊆ nullSubgroup R := by
  rintro _ ⟨w,hw,rfl⟩
  exact ⟨w,rfl,1,by simpa using (Homotopy.move (Move.face [] [] w hw))⟩

/-- Null words in the ordinary presented group have a finite area-counted
word disk. No boundedness, reducedness or planarity premise is required. -/
theorem existence {R : Set (Word A)} (w : Word A)
    (h : PresentedGroup.mk (FreeGroup.mk '' R) (FreeGroup.mk w) = 1) :
    ∃ n, Homotopy R w [] n := by
  have hg := PresentedGroup.mk_eq_one_iff.mp h
  have hh := (Subgroup.normalClosure_le_normal (relators_in_null R)) hg
  obtain ⟨v,he,n,hv⟩ := hh
  exact ⟨n,by simpa using (Homotopy.free he.symm).trans hv⟩

lemma move_sound {R : Set (Word A)} {u v : Word A} {n : ℕ} (h : Move R u v n) :
    PresentedGroup.mk (FreeGroup.mk '' R) (FreeGroup.mk u) =
      PresentedGroup.mk (FreeGroup.mk '' R) (FreeGroup.mk v) := by
  let f := PresentedGroup.mk (FreeGroup.mk '' R)
  cases h with
  | free h => exact congrArg f (Quot.sound h)
  | face l r w h =>
    have hw : f (FreeGroup.mk w) = 1 := PresentedGroup.one_of_mem ⟨w,h,rfl⟩
    change f _ = f _
    simp only [← FreeGroup.mul_mk,map_mul,hw,mul_one]
  | reverseFace l r w h =>
    have hw : f (FreeGroup.mk w) = 1 := PresentedGroup.one_of_mem ⟨w,h,rfl⟩
    change f _ = f _
    simp only [← FreeGroup.mul_mk,← FreeGroup.inv_mk,map_mul,map_inv,hw,inv_one,mul_one]

lemma sound {R : Set (Word A)} {u v : Word A} {n : ℕ} (h : Homotopy R u v n) :
    PresentedGroup.mk (FreeGroup.mk '' R) (FreeGroup.mk u) =
      PresentedGroup.mk (FreeGroup.mk '' R) (FreeGroup.mk v) := by
  induction h with
  | refl => rfl
  | move h => exact move_sound h
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'

end HyperbolicObstruction.WordPictures
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/WordSubstitution.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.WordPictures
variable {A B : Type*}
variable (c : A × Bool → Word B) (hc : ∀ e, c (e.1,!e.2) = FreeGroup.invRev (c e))

include hc

lemma substitute_reverse (z : Word A) :
    (FreeGroup.invRev z).flatMap c = FreeGroup.invRev (z.flatMap c) := by
  induction z with
  | nil => rfl
  | cons e z ih =>
    rw [FreeGroup.invRev_cons,List.flatMap_append,ih,List.flatMap_cons,FreeGroup.invRev_append]
    congr 1
    change c (e.1,!e.2) ++ [] = FreeGroup.invRev (c e)
    simpa only [List.append_nil] using hc e

lemma substitute_free_step {z t : Word A} (h : FreeGroup.Red.Step z t) :
    FreeGroup.mk (z.flatMap c) = FreeGroup.mk (t.flatMap c) := by
  cases h with
  | @not l r x b =>
    simp only [List.flatMap_append,List.flatMap_cons]
    rw [hc (x,b)]
    simp only [← FreeGroup.mul_mk,← FreeGroup.inv_mk]
    group

namespace Move
variable {R : Set (Word A)} {S : Set (Word B)} {C k : ℕ}
variable (hR : ∀ z ∈ R, ∃ a ≤ C, Homotopy S (z.flatMap c) [] a)
include hR

lemma substitute {z t : Word A} (h : Move R z t k) :
    ∃ a ≤ C * k, Homotopy S (z.flatMap c) (t.flatMap c) a := by
  cases h with
  | free h => exact ⟨0,by simp,Homotopy.free (substitute_free_step c hc h)⟩
  | face l r z hz =>
    obtain ⟨a,ha,hh⟩ := hR z hz
    refine ⟨a,by simpa using ha,?_⟩
    simpa only [List.flatMap_append,List.append_nil] using hh.contextual (l.flatMap c) (r.flatMap c)
  | reverseFace l r z hz =>
    obtain ⟨a,ha,hh⟩ := hR z hz
    refine ⟨a,by simpa using ha,?_⟩
    simpa only [List.flatMap_append,substitute_reverse c hc,FreeGroup.invRev_empty,List.append_nil] using
      hh.reverse.contextual (l.flatMap c) (r.flatMap c)
end Move

namespace Homotopy
variable {R : Set (Word A)} {S : Set (Word B)} {C k : ℕ}
variable (hR : ∀ z ∈ R, ∃ a ≤ C, Homotopy S (z.flatMap c) [] a)
include hR

/-- Quantitative substitution of proved literal relator disks. All contexts,
free folds, reverse relators and intermediate words are retained. -/
theorem substitute {z t : Word A} (h : Homotopy R z t k) :
    ∃ a ≤ C * k, Homotopy S (z.flatMap c) (t.flatMap c) a := by
  induction h with
  | refl => exact ⟨0,by simp,Homotopy.refl _⟩
  | move h => exact h.substitute c hc hR
  | symm h ih => obtain ⟨a,ha,hh⟩ := ih; exact ⟨a,ha,hh.symm⟩
  | trans h h' ih ih' =>
    obtain ⟨a,ha,hh⟩ := ih
    obtain ⟨b,hb,hh'⟩ := ih'
    exact ⟨a+b,by rw [Nat.mul_add]; exact Nat.add_le_add ha hb,hh.trans hh'⟩
end Homotopy
end HyperbolicObstruction.WordPictures
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/WordPicture.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.WordPictures
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u
variable {A : Type u}

def invLetter (a : A × Bool) : A × Bool := (a.1,!a.2)
@[simp] lemma invLetter_invLetter (a : A × Bool) : invLetter (invLetter a) = a := by
  rcases a with ⟨a,b⟩; cases b <;> rfl

def SymmetricRelator (R : Set (Word A)) (w : Word A) : Prop :=
  w ∈ R ∨ FreeGroup.invRev w ∈ R

lemma symmetricRelator_inv {R : Set (Word A)} {w : Word A} (h : SymmetricRelator R w) :
    SymmetricRelator R (FreeGroup.invRev w) := by
  rcases h with h | h
  · exact Or.inr (by simpa using h)
  · exact Or.inl h

/-- Finite, genuinely genus-zero van Kampen side-pairings, with a literal
outside word and enumerated indexed relator boundaries on every interior
face. There is no disk-existence or isoperimetric field. -/
structure WordPicture (R : Set (Word A)) (w : Word A) where
  Dart : Type
  [finite : Fintype Dart]
  [decEq : DecidableEq Dart]
  pairing : PictureMap Dart
  genusZero : pairing.GenusZero
  label : Dart → A × Bool
  paired : ∀ x, label (pairing.edge x) = invLetter (label x)
  outside : List Dart
  boundary : IsBoundary pairing.face outside
  word : outside.map label = w
  interior : ∀ x, x ∉ outside → ∃ xs : List Dart,
    IsBoundary pairing.face xs ∧ x ∈ xs ∧ SymmetricRelator R (xs.map label)
attribute [instance] WordPicture.finite WordPicture.decEq

namespace WordPicture
variable {R : Set (Word A)} {w : Word A} (P : WordPicture R w)

lemma respects : P.pairing.Respects P.label (fun _ => ()) invLetter :=
  ⟨fun _ => rfl,P.paired⟩

def mirror : WordPicture R (FreeGroup.invRev w) where
  Dart := P.Dart
  pairing := P.pairing.mirror
  genusZero := P.pairing.mirror_genusZero P.genusZero
  label := invLetter ∘ P.label
  paired := fun x => by
    change invLetter (P.label (P.pairing.edge x)) = invLetter (invLetter (P.label x))
    rw [P.paired]
  outside := P.outside.reverse
  boundary := P.boundary.reverse
  word := by
    simp only [List.map_reverse,List.map_map,← P.word,FreeGroup.invRev]
    rfl
  interior := by
    intro x hx
    have hx' : x ∉ P.outside := by simpa using hx
    obtain ⟨xs,hs,hm,hr⟩ := P.interior x hx'
    refine ⟨xs.reverse,hs.reverse,by simpa using hm,?_⟩
    convert symmetricRelator_inv hr using 1
    simp only [List.map_reverse,List.map_map,FreeGroup.invRev]
    rfl

/-- No faces are required to fill the empty word. -/
def empty (R : Set (Word A)) : WordPicture R [] where
  Dart := PEmpty
  pairing := {
    face := 1
    edge := 1
    edge_sq := one_mul _
    edge_ne := fun x => PEmpty.elim x }
  genusZero := by
    simp only [PictureMap.GenusZero,PictureMap.euler,PictureMap.vertex,
      cycles,defect,Fintype.card_pempty,one_mul,support_one,Finset.card_empty,
      cycleType_one,Multiset.card_zero,Nat.cast_zero,sub_zero,add_zero,Int.zero_ediv,
      zero_eq_mul]
    right
    norm_cast
    apply Nat.card_eq_zero.mpr
    exact Or.inl ⟨fun x => Quotient.inductionOn x (fun x => PEmpty.elim x)⟩
  label := PEmpty.elim
  paired := fun x => PEmpty.elim x
  outside := []
  boundary := ⟨by simp,fun _ h => False.elim (List.not_mem_nil h)⟩
  word := rfl
  interior := fun x => PEmpty.elim x

end WordPicture
end HyperbolicObstruction.WordPictures
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/WordPictureBase.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable

lemma finRange_boundary (n : ℕ) : IsBoundary (finRotate n) (List.finRange n) := by
  refine ⟨List.nodup_finRange n,?_⟩
  intro x _
  let : NeZero n := x.neZero
  have hi : x.val < (List.finRange n).length := by simp
  have hh := List.formPerm_apply_getElem (List.finRange n) (List.nodup_finRange n) x.val hi
  simp only [List.length_finRange,List.getElem_finRange] at hh
  have he : (List.finRange n).formPerm x = ⟨(x.val+1)%n,Nat.mod_lt _ (NeZero.pos n)⟩ := hh
  rw [he,finRotate_apply]
  apply Fin.ext
  change (x.val + 1 % n) % n = (x.val + 1) % n
  exact Nat.add_mod_mod _ _ _

end HyperbolicObstruction.PictureSwitch

namespace HyperbolicObstruction.WordPictures
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {A : Type*} {R : Set (Word A)} {w : Word A}
namespace WordPicture

/-- The two sides of a genuine relator disk and its distinguished exterior.
Every side is separately indexed, even when its letter is repeated. -/
def polygon (hw : w ∈ R) (hne : w ≠ []) : WordPicture R w where
  Dart := Bool × Fin w.length
  pairing := PolygonSphere.pairing (finRotate w.length)
  genusZero := PolygonSphere.genusZero _
    (fun i j => (finRange_boundary _).sameCycle (List.mem_finRange i) (List.mem_finRange j))
    ⟨0,List.length_pos_iff.mpr hne⟩
  label := fun x => if x.1 then w[x.2.val] else invLetter w[x.2.val]
  paired := by
    rintro ⟨b,i⟩
    cases b <;> simp [PolygonSphere.pairing,PolygonSphere.flip,invLetter_invLetter]
  outside := (List.finRange w.length).map (fun i => (true,i))
  boundary := (finRange_boundary _).map (fun i => (true,i))
    (fun i j h => congrArg Prod.snd h) (fun _ => rfl)
  word := by
    simp only [List.map_map,Function.comp_def,ite_true]
    exact List.map_getElem_finRange w
  interior := by
    rintro ⟨b,i⟩ hx
    cases b with
    | true => exact False.elim (hx (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩))
    | false =>
      refine ⟨(List.finRange w.length).reverse.map (fun i => (false,i)),
        (finRange_boundary _).reverse.map (fun i => (false,i))
          (fun i j h => congrArg Prod.snd h) (fun _ => rfl),?_,?_⟩
      · exact List.mem_map.mpr ⟨i,by simp,rfl⟩
      · have he : List.map (fun x : Bool × Fin w.length => if x.1 then w[x.2.val] else invLetter w[x.2.val])
            ((List.finRange w.length).reverse.map (fun i => (false,i))) = FreeGroup.invRev w := by
          simp only [List.map_map,Function.comp_def,Bool.false_eq_true,ite_false,List.map_reverse]
          change ((List.finRange w.length).map (invLetter ∘ fun i => w[i.val])).reverse = _
          rw [← List.map_map,List.map_getElem_finRange]
          rfl
        rw [he]
        exact Or.inr (by simpa using hw)

lemma of_relator (hw : w ∈ R) : Nonempty (WordPicture R w) := by
  by_cases h : w = []
  · subst w; exact ⟨empty R⟩
  · exact ⟨polygon hw h⟩

/-- A freely canceling pair is the boundary of a single thickened edge,
with no interior cell. -/
def freePair (R : Set (Word A)) (a : A × Bool) : WordPicture R [a,invLetter a] where
  Dart := Bool
  pairing := {
    face := swap false true
    edge := swap false true
    edge_sq := swap_mul_self _ _
    edge_ne := by intro b; cases b <;> decide }
  genusZero := by
    let M : PictureMap Bool := {
      face := swap false true
      edge := swap false true
      edge_sq := swap_mul_self _ _
      edge_ne := by intro b; cases b <;> decide }
    change M.GenusZero
    have hc : ∀ x y, M.components x y := by
      intro x y
      cases x <;> cases y
      · exact M.components.refl' _
      · exact M.edge_le_components (SameCycle.rfl (f := M.edge) (x := false)).apply_right
      · exact M.edge_le_components (SameCycle.rfl (f := M.edge) (x := true)).apply_right
      · exact M.components.refl' _
    let : Subsingleton (Quotient M.components) := ⟨by
      intro x y
      induction x,y using Quotient.inductionOn₂ with
      | h x y => exact Quotient.sound (hc x y)⟩
    have hd : Nat.card (Quotient M.components) = 1 := Nat.card_unique
    change M.euler = 2 * (Nat.card (Quotient M.components) : ℤ)
    rw [hd]
    norm_num [M,PictureMap.euler,PictureMap.vertex,cycles,defect]
    rw [isSwap_iff_cycleType.mp (show (swap false true).IsSwap from ⟨false,true,by decide,rfl⟩)]
    norm_num
  label := fun b => if b then invLetter a else a
  paired := by
    intro b
    cases b <;> simp [invLetter_invLetter]
  outside := [false,true]
  boundary := ⟨by simp,fun _ _ => rfl⟩
  word := rfl
  interior := by intro b hb; cases b <;> exact False.elim (hb (by simp))

end WordPicture
end HyperbolicObstruction.WordPictures
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/WordPictureAppend.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
namespace IsBoundary
variable {D : Type*} [DecidableEq D] {f : Perm D} {xs ys : List D}
lemma splice_nonempty (hx : IsBoundary f xs) (hy : IsBoundary f ys)
    (hxn : xs ≠ []) (hyn : ys ≠ []) (hd : ∀ x ∈ xs, x ∉ ys) :
    IsBoundary (f * swap (xs.getLast hxn) (ys.getLast hyn)) (xs++ys) := by
  obtain ⟨b,r,rfl⟩ := List.exists_cons_of_ne_nil hyn
  have h := splice_append (l := xs.dropLast) (a := xs.getLast hxn)
    (by simpa only [List.dropLast_append_getLast] using hx) hy
    (by simpa only [List.dropLast_append_getLast] using hd)
  simpa only [List.dropLast_append_getLast] using h
lemma splice_away (hx : IsBoundary f xs) {a b : D} (ha : a ∉ xs) (hb : b ∉ xs) :
    IsBoundary (f * swap a b) xs := by
  refine ⟨hx.nodup,?_⟩
  intro x hm
  have hxa : x ≠ a := fun h => ha (h ▸ hm)
  have hxb : x ≠ b := fun h => hb (h ▸ hm)
  rw [mul_apply,swap_apply_of_ne_of_ne hxa hxb]
  exact hx.turn x hm
end IsBoundary
end HyperbolicObstruction.PictureSwitch

namespace HyperbolicObstruction.WordPictures
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {A : Type*} {R : Set (Word A)} {u v : Word A}
namespace WordPicture
variable (P : WordPicture R u) (Q : WordPicture R v)

/-- Literal concatenation by a genus-zero connected sum at exterior corners. -/
def appendNonempty (hp : P.outside ≠ []) (hq : Q.outside ≠ []) : WordPicture R (u++v) where
  Dart := P.Dart ⊕ Q.Dart
  pairing := (P.pairing.sum Q.pairing).splice
    (Sum.inl (P.outside.getLast hp)) (Sum.inr (Q.outside.getLast hq))
  genusZero := (P.pairing.sum Q.pairing).splice_genusZero
    (P.pairing.sum_genusZero Q.pairing P.genusZero Q.genusZero) _ _
    (P.pairing.sum_not_components Q.pairing _ _)
  label := Sum.elim P.label Q.label
  paired := by
    intro x; cases x with
    | inl x => exact P.paired x
    | inr x => exact Q.paired x
  outside := P.outside.map Sum.inl ++ Q.outside.map Sum.inr
  boundary := by
    have hp' : P.outside.map (Sum.inl (β := Q.Dart)) ≠ [] := by simpa using hp
    have hq' : Q.outside.map (Sum.inr (α := P.Dart)) ≠ [] := by simpa using hq
    have h := IsBoundary.splice_nonempty
      (P.boundary.map (g := (P.pairing.sum Q.pairing).face) (Sum.inl (β := Q.Dart)) Sum.inl_injective (fun _ => rfl))
      (Q.boundary.map (g := (P.pairing.sum Q.pairing).face) (Sum.inr (α := P.Dart)) Sum.inr_injective (fun _ => rfl))
      hp' hq' (by simp only [List.mem_map]; rintro z ⟨x,hx,rfl⟩ ⟨y,hy,he⟩; cases he)
    simpa only [List.getLast_map,PictureMap.splice] using h
  word := by simp only [List.map_append,List.map_map,Function.comp_def,Sum.elim_inl,Sum.elim_inr,P.word,Q.word]
  interior := by
    intro z hz
    cases z with
    | inl x =>
      have hx : x ∉ P.outside := by intro hx; exact hz (List.mem_append_left _ (List.mem_map.mpr ⟨x,hx,rfl⟩))
      obtain ⟨xs,hxs,hxm,hr⟩ := P.interior x hx
      have hdis : ∀ a ∈ xs, a ∉ P.outside := by
        intro a ha hoa
        exact hx (P.boundary.mem_of_sameCycle hoa (hxs.sameCycle ha hxm))
      refine ⟨xs.map Sum.inl,?_,List.mem_map.mpr ⟨x,hxm,rfl⟩,?_⟩
      · exact (hxs.map (Sum.inl (β := Q.Dart)) Sum.inl_injective (fun _ => rfl)).splice_away
          (by simp only [List.mem_map]; rintro ⟨y,hy,he⟩; exact hdis y hy (Sum.inl.inj he ▸ List.getLast_mem hp))
          (by simp)
      · simpa only [List.map_map,Function.comp_def,Sum.elim_inl] using hr
    | inr x =>
      have hx : x ∉ Q.outside := by intro hx; exact hz (List.mem_append_right _ (List.mem_map.mpr ⟨x,hx,rfl⟩))
      obtain ⟨xs,hxs,hxm,hr⟩ := Q.interior x hx
      have hdis : ∀ a ∈ xs, a ∉ Q.outside := by
        intro a ha hoa
        exact hx (Q.boundary.mem_of_sameCycle hoa (hxs.sameCycle ha hxm))
      refine ⟨xs.map Sum.inr,?_,List.mem_map.mpr ⟨x,hxm,rfl⟩,?_⟩
      · exact (hxs.map (Sum.inr (α := P.Dart)) Sum.inr_injective (fun _ => rfl)).splice_away
          (by simp)
          (by simp only [List.mem_map]; rintro ⟨y,hy,he⟩; exact hdis y hy (Sum.inr.inj he ▸ List.getLast_mem hq))
      · simpa only [List.map_map,Function.comp_def,Sum.elim_inr] using hr

def append : WordPicture R (u++v) := by
  by_cases hp : P.outside = []
  · have hu : u = [] := by rw [← P.word,hp]; rfl
    simpa only [hu,List.nil_append] using Q
  by_cases hq : Q.outside = []
  · have hv : v = [] := by rw [← Q.word,hq]; rfl
    simpa only [hv,List.append_nil] using P
  exact P.appendNonempty Q hp hq
end WordPicture
end HyperbolicObstruction.WordPictures
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/WordPictureExist.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
namespace IsBoundary
variable {D : Type*} [DecidableEq D] {f : Perm D} {xs : List D}
lemma rotate (h : IsBoundary f xs) (n : ℕ) : IsBoundary f (xs.rotate n) := by
  refine ⟨by simpa using h.nodup,?_⟩
  intro x hx
  rw [List.formPerm_rotate _ h.nodup]
  exact h.turn x (List.mem_rotate.mp hx)
end IsBoundary
end HyperbolicObstruction.PictureSwitch

namespace HyperbolicObstruction.WordPictures
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {A : Type*} {R : Set (Word A)} {w : Word A}
namespace WordPicture
variable (P : WordPicture R w)

def rotate (n : ℕ) : WordPicture R (w.rotate n) where
  Dart := P.Dart
  pairing := P.pairing
  genusZero := P.genusZero
  label := P.label
  paired := P.paired
  outside := P.outside.rotate n
  boundary := P.boundary.rotate n
  word := by rw [List.map_rotate,P.word]
  interior := by intro x hx; exact P.interior x (by simpa using hx)

def conjugateLetter (a : A × Bool) : WordPicture R (a::(w++[invLetter a])) := by
  have P' := (P.append (freePair R (invLetter a))).rotate (w.length+1)
  have he : (w++[invLetter a,invLetter (invLetter a)]).rotate (w.length+1) =
      a::(w++[invLetter a]) := by
    rw [invLetter_invLetter]
    have hh := List.rotate_append_length_eq (w++[invLetter a]) [a]
    simpa only [List.append_assoc,List.singleton_append,List.length_append,List.length_singleton] using hh
  rw [he] at P'
  exact P'

def conjugate (q : Word A) : WordPicture R (q++w++FreeGroup.invRev q) := by
  induction q with
  | nil => simpa using P
  | cons a q ih =>
    have h := ih.conjugateLetter a
    rw [FreeGroup.invRev_cons,show FreeGroup.invRev [a] = [invLetter a] from rfl]
    simpa only [List.cons_append,List.append_assoc] using h
end WordPicture

/-- Elements represented by actual finite genus-zero diagrams. The subgroup
and its normality are proved by gluing, reflecting and attaching a whisker. -/
def pictureSubgroup (R : Set (Word A)) : Subgroup (FreeGroup A) where
  carrier g := ∃ w, FreeGroup.mk w = g ∧ Nonempty (WordPicture R w)
  one_mem' := ⟨[],rfl,⟨WordPicture.empty R⟩⟩
  mul_mem' := by
    rintro _ _ ⟨u,rfl,⟨P⟩⟩ ⟨v,rfl,⟨Q⟩⟩
    exact ⟨u++v,rfl,⟨P.append Q⟩⟩
  inv_mem' := by
    rintro _ ⟨u,rfl,⟨P⟩⟩
    exact ⟨FreeGroup.invRev u,rfl,⟨P.mirror⟩⟩

instance (R : Set (Word A)) : (pictureSubgroup R).Normal where
  conj_mem := by
    rintro _ ⟨u,rfl,⟨P⟩⟩ g
    obtain ⟨q,rfl⟩ := Quot.exists_rep g
    exact ⟨q++u++FreeGroup.invRev q,rfl,⟨P.conjugate q⟩⟩

/-- Van Kampen realization at the freely represented boundary level: every
null element has an actual finite genus-zero side-pairing with only the
specified relator faces. The next literal-boundary step is free folding. -/
theorem picture_existence {R : Set (Word A)} (w : Word A)
    (h : PresentedGroup.mk (FreeGroup.mk '' R) (FreeGroup.mk w) = 1) :
    ∃ v, FreeGroup.mk v = FreeGroup.mk w ∧ Nonempty (WordPicture R v) := by
  apply (Subgroup.normalClosure_le_normal (N := pictureSubgroup R) ?_) (PresentedGroup.mk_eq_one_iff.mp h)
  rintro _ ⟨v,hv,rfl⟩
  exact ⟨v,rfl,WordPicture.of_relator hv⟩

end HyperbolicObstruction.WordPictures
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/CycleDecomposition.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.ConeWalks
open SimpleGraph
variable {V A : Type*} {G : SimpleGraph V} [AddCommGroup A]

def chain (c : G.Dart → A) {u v : V} (p : G.Walk u v) : A := (p.darts.map c).sum
@[simp] lemma chain_nil (c : G.Dart → A) (u : V) : chain c (.nil : G.Walk u u) = 0 := rfl
@[simp] lemma chain_cons (c : G.Dart → A) {u v w : V} (h : G.Adj u v) (p : G.Walk v w) :
    chain c (.cons h p) = c ⟨(u,v),h⟩ + chain c p := rfl
@[simp] lemma chain_append (c : G.Dart → A) {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    chain c (p.append q) = chain c p + chain c q := by simp [chain]

/-- A simple loop with its actual base vertex and edge traversals. -/
abbrev Circuit (G : SimpleGraph V) := Σ a : V, {p : G.Walk a a // p.IsCycle}
def perimeter (cs : List (Circuit G)) : ℕ := (cs.map (fun c => c.2.val.length)).sum
def total (c : G.Dart → A) (cs : List (Circuit G)) : A := (cs.map (fun q => chain c q.2.val)).sum
@[simp] lemma perimeter_nil : perimeter ([] : List (Circuit G)) = 0 := rfl
@[simp] lemma perimeter_cons (q : Circuit G) (cs : List (Circuit G)) :
    perimeter (q::cs) = q.2.val.length + perimeter cs := rfl
@[simp] lemma total_nil (c : G.Dart → A) : total c [] = 0 := rfl
@[simp] lemma total_cons (c : G.Dart → A) (q : Circuit G) (cs : List (Circuit G)) :
    total c (q::cs) = chain c q.2.val + total c cs := rfl

lemma short_loop_chain (c : G.Dart → A) (hc : ∀ d, c d.symm = -c d)
    {u v : V} (h : G.Adj u v) (p : G.Walk v u) (hp : p.length + 1 < 3) :
    chain c (.cons h p) = 0 := by
  cases p with
  | nil => exact (h.ne rfl).elim
  | @cons v w u h' p =>
    have hp0 : p.length = 0 := by simp only [Walk.length_cons] at hp; omega
    have hn := Walk.length_eq_zero_iff.mp hp0
    cases hn
    have hh := hc ⟨(u,v),h⟩
    simpa only [chain_cons,chain_nil,add_zero,hh,add_neg_cancel] using
      (show c ⟨(u,v),h⟩ + c ⟨(v,u),h'⟩ = 0 by
        rw [show c ⟨(v,u),h'⟩ = -c ⟨(u,v),h⟩ from hh,add_neg_cancel])

/-- Loop erasure WITH the removed simple circuits retained, preserving the
exact signed edge chain. This is stronger than existence of an elementary
cycle and does not discard a nonzero cellular chain. -/
theorem decompose_walk (c : G.Dart → A) (hc : ∀ d, c d.symm = -c d)
    {u v : V} (p : G.Walk u v) :
    ∃ (q : G.Walk u v) (cs : List (Circuit G)), q.IsPath ∧
      chain c p = chain c q + total c cs ∧ q.length + perimeter cs ≤ p.length := by
  classical
  induction p with
  | nil => exact ⟨.nil,[],Walk.IsPath.nil,by simp,by simp⟩
  | @cons u v w h p ih =>
    obtain ⟨q,cs,hq,he,hl⟩ := ih
    by_cases hu : u ∈ q.support
    · let a := q.takeUntil u hu
      let b := q.dropUntil u hu
      have hab : a.append b = q := q.take_spec hu
      have ha : a.IsPath := hq.takeUntil hu
      have hb : b.IsPath := hq.dropUntil hu
      have hlab : a.length + b.length = q.length := by rw [← Walk.length_append,hab]
      have heab : chain c a + chain c b = chain c q := by rw [← chain_append,hab]
      by_cases hlen : 3 ≤ a.length + 1
      · have hcy : (Walk.cons h a).IsCycle := by
          apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
          exact ⟨by simpa using ha,hlen⟩
        refine ⟨b,⟨u,⟨Walk.cons h a,hcy⟩⟩::cs,hb,?_,?_⟩
        · simp only [chain_cons,total_cons]
          rw [he,← heab]
          abel
        · simp only [perimeter_cons,Walk.length_cons]
          omega
      · have hz := short_loop_chain c hc h a (by omega)
        refine ⟨b,cs,hb,?_,?_⟩
        · rw [chain_cons,he,← heab]
          have hz' : c ⟨(u,v),h⟩ + chain c a = 0 := hz
          calc
            _ = (c ⟨(u,v),h⟩ + chain c a) + (chain c b + total c cs) := by abel
            _ = _ := by rw [hz',zero_add]
        · simp only [Walk.length_cons]
          omega
    · refine ⟨.cons h q,cs,hq.cons hu,?_,?_⟩
      · simp only [chain_cons,he,add_assoc]
      · simp only [Walk.length_cons]
        omega

/-- Every closed macro walk splits into simple cycles and cancelling
backtracks, with exact signed cone chain and nonincreasing total perimeter. -/
theorem decompose_closed (c : G.Dart → A) (hc : ∀ d, c d.symm = -c d)
    {u : V} (p : G.Walk u u) :
    ∃ cs : List (Circuit G), chain c p = total c cs ∧ perimeter cs ≤ p.length := by
  obtain ⟨q,cs,hq,he,hl⟩ := decompose_walk c hc p
  have hn := Walk.isPath_iff_nil.mp hq
  cases hn
  exact ⟨cs,by simpa using he,by simpa using hl⟩

end HyperbolicObstruction.ConeWalks
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/BigonRemove.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*}
namespace PictureMap
variable {M : PictureMap D} {a b : D}

structure Bigon (a b : D) : Prop where
  ne : a ≠ b
  forward : M.face a = b
  backward : M.face b = a

namespace Bigon
variable (h : M.Bigon a b)
include h

lemma face_invariant (x : D) : OffPair a b (M.face x) ↔ OffPair a b x := by
  have h₁ : M.face x = a ↔ x = b := by rw [← h.backward]; exact M.face.apply_eq_iff_eq
  have h₂ : M.face x = b ↔ x = a := by rw [← h.forward]; exact M.face.apply_eq_iff_eq
  simp only [OffPair,ne_eq,h₁,h₂,and_comm]

lemma switching_vertex : M.vertex.SameCycle a (M.edge b) := by
  have hh : M.vertex (M.edge b) = a := by rw [vertex,mul_apply,M.edge_edge,h.backward]
  exact (hh ▸ (SameCycle.rfl (x := M.edge b)).apply_right).symm

variable [DecidableEq D]

lemma switched_pair : (M.switch a (M.edge b)).edge a = b := by
  change swap a (M.edge b) (M.edge (swap a (M.edge b) a)) = b
  rw [swap_apply_left,M.edge_edge,swap_apply_of_ne_of_ne h.ne.symm (M.edge_ne b).symm]

lemma switched_back : (M.switch a (M.edge b)).edge b = a := by
  have hh := congrArg (M.switch a (M.edge b)).edge h.switched_pair
  simpa only [edge_edge] using hh.symm

lemma edge_invariant (x : D) : OffPair a b ((M.switch a (M.edge b)).edge x) ↔ OffPair a b x := by
  have h₁ : (M.switch a (M.edge b)).edge x = a ↔ x = b := by
    simpa only [h.switched_back] using ((M.switch a (M.edge b)).edge.apply_eq_iff_eq (x := x) (y := b))
  have h₂ : (M.switch a (M.edge b)).edge x = b ↔ x = a := by
    simpa only [h.switched_pair] using ((M.switch a (M.edge b)).edge.apply_eq_iff_eq (x := x) (y := a))
  simp only [OffPair,ne_eq,h₁,h₂,and_comm]

/-- The zero-chain backtracking bigon is first pinched off by a legal vertex
switch and then deleted as a whole component. Its other edge contacts need
not initially meet one another. -/
def remove : PictureMap {x // OffPair a b x} :=
  (M.switch a (M.edge b)).restrict (OffPair a b) h.face_invariant h.edge_invariant

lemma remove_face (x : {x // OffPair a b x}) : (h.remove.face x).val = M.face x.val := rfl

lemma remove_genusZero [Fintype D] (hG : M.GenusZero) : h.remove.GenusZero := by
  exact (M.switch a (M.edge b)).restrict_genusZero (OffPair a b)
    (M.switch_genusZero_general hG a (M.edge b) h.switching_vertex)
    h.face_invariant h.edge_invariant

lemma remove_respects {L V : Type*} {label : D → L} {start : L → V} {rev : L → L}
    (hM : M.Respects label start rev) (hab : label a = rev (label b)) :
    h.remove.Respects (label ∘ Subtype.val) start rev := by
  have hs := switch_respects hM (a := a) (b := M.edge b) (hab.trans (hM.2 b).symm)
  exact ⟨fun x => hs.1 x.val,fun x => hs.2 x.val⟩

lemma remove_closed {V : Type*} {source target : D → V}
    (hc : M.FaceClosed source target) : h.remove.FaceClosed (source ∘ Subtype.val) (target ∘ Subtype.val) :=
  fun x => hc x.val

lemma remove_kind {C : Type*} {kind : D → C} (hk : M.FaceKind kind) :
    h.remove.FaceKind (kind ∘ Subtype.val) := fun x => hk x.val

end Bigon
end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/BoundaryFold.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]
namespace PictureMap
variable (M : PictureMap D) {a b : D} (hab : a ≠ b) (hnext : M.face a = b)

/-- Pinch the two consecutive boundary sides off as a genuine bigon. The
other side pairs are unchanged, and the remaining boundary bypasses them. -/
def boundaryPinch (_ : a ≠ b) (_ : M.face a = b) : PictureMap D := M.splice b (M.face⁻¹ a)

omit [Fintype D] in
lemma boundaryPinch_bigon : (M.boundaryPinch hab hnext).Bigon a b := by
  have har : a ≠ M.face⁻¹ a := by
    intro h
    have hh := congrArg M.face h
    simp only [Perm.inv_def,Equiv.apply_symm_apply] at hh
    exact hab (hnext.symm.trans hh).symm
  refine ⟨hab,?_,?_⟩
  · change M.face (swap b (M.face⁻¹ a) a) = b
    rw [swap_apply_of_ne_of_ne hab har,hnext]
  · change M.face (swap b (M.face⁻¹ a) b) = a
    rw [swap_apply_left,Perm.inv_def,Equiv.apply_symm_apply]

lemma boundaryPinch_genusZero (hG : M.GenusZero) : (M.boundaryPinch hab hnext).GenusZero := by
  by_cases he : b = M.face⁻¹ a
  · have he' : M.boundaryPinch hab hnext = M := by
      apply PictureMap.ext
      · ext x
        simp [boundaryPinch,splice,he]
      · rfl
    rwa [he']
  · apply M.split_genusZero hG b (M.face⁻¹ a) he
    have h₁ : M.face.SameCycle a b := hnext ▸ (SameCycle.rfl (f := M.face) (x := a)).apply_right
    have h₂ : M.face.SameCycle (M.face⁻¹ a) a := by
      simpa only [Perm.inv_def,Equiv.apply_symm_apply] using (SameCycle.rfl (f := M.face) (x := M.face⁻¹ a)).apply_right
    exact h₁.symm.trans h₂.symm

variable {L V : Type*} {label : D → L} {start : L → V} {rev : L → L}

omit [Fintype D] in
lemma boundaryPinch_respects (hM : M.Respects label start rev)
    (hc : label a = rev (label b)) :
    (M.boundaryPinch hab hnext).Respects label start rev := by
  have hr : start (label (M.edge (M.face⁻¹ a))) = start (label a) := by
    have h := hM.1 (M.edge (M.face⁻¹ a))
    simpa only [vertex,mul_apply,M.edge_edge,Perm.inv_def,Equiv.apply_symm_apply] using h.symm
  have hv : start (label (M.edge b)) = start (label (M.edge (M.face⁻¹ a))) := by
    rw [hr,hM.2 b,← hc]
  constructor
  · intro x
    rw [boundaryPinch,M.splice_vertex,mul_apply,hM.1]
    exact Equiv.apply_swap_eq_self (v := start ∘ label) hv x
  · exact hM.2

/-- Literal free boundary cancellation, valid even when either canceled
side was paired to an interior side or to another part of the outside.
It is a genus-zero operation, not an assumed disk replacement. -/
def boundaryFold : PictureMap {x // OffPair a b x} :=
  (M.boundaryPinch_bigon hab hnext).remove

lemma boundaryFold_genusZero (hG : M.GenusZero) : (M.boundaryFold hab hnext).GenusZero :=
  (M.boundaryPinch_bigon hab hnext).remove_genusZero (M.boundaryPinch_genusZero hab hnext hG)

omit [Fintype D] in
lemma boundaryFold_respects (hM : M.Respects label start rev)
    (hc : label a = rev (label b)) :
    (M.boundaryFold hab hnext).Respects (label ∘ Subtype.val) start rev :=
  (M.boundaryPinch_bigon hab hnext).remove_respects (M.boundaryPinch_respects hab hnext hM hc) hc

omit [Fintype D] in
lemma boundaryFold_face (x : {x // OffPair a b x}) :
    (M.boundaryFold hab hnext).face x = erasePair M.face hab x := by
  apply Subtype.ext
  change M.face (swap b (M.face⁻¹ a) x.val) = bypassPair M.face a b x.val
  rw [bypassPair,bypass_away _ b x.val x.property.2,bypass_away M.face a x.val x.property.1]
  by_cases hx : M.face x.val = a
  · have hxr : x.val = M.face⁻¹ a := M.face.injective (by simpa only [Perm.inv_def,Equiv.apply_symm_apply] using hx)
    have hba : M.face b ≠ a := by
      intro h
      exact x.property.2 (M.face.injective (hx.trans h.symm))
    rw [ite_eq_left hx,hnext,ite_eq_left rfl,bypass_away M.face a b hab.symm,ite_eq_right hba,
      hxr,swap_apply_right]
  · have hxr : x.val ≠ M.face⁻¹ a := by intro h; apply hx; rw [h,Perm.inv_def,Equiv.apply_symm_apply]
    have hxb : M.face x.val ≠ b := by
      intro h
      exact x.property.1 (M.face.injective (h.trans hnext.symm))
    rw [swap_apply_of_ne_of_ne x.property.2 hxr,ite_eq_right hx,ite_eq_right hxb]

lemma boundaryFold_face_orbits (x y : {x // OffPair a b x}) :
    (M.boundaryFold hab hnext).face.SameCycle x y ↔ M.face.SameCycle x.val y.val := by
  have he : (M.boundaryFold hab hnext).face = erasePair M.face hab := by
    apply Equiv.ext
    exact M.boundaryFold_face hab hnext
  rw [he]
  exact erasePair_orbits M.face hab x y

omit [Fintype D] in
/-- No cell-side index on another face changes. This is the compatibility
needed to turn algebraic free reduction into an actual mapped disk picture. -/
lemma boundaryFold_other_face (x : {x // OffPair a b x})
    (hx : ¬ M.face.SameCycle a x.val) :
    ((M.boundaryFold hab hnext).face x).val = M.face x.val := by
  change M.face (swap b (M.face⁻¹ a) x.val) = M.face x.val
  apply congrArg M.face
  apply swap_apply_of_ne_of_ne x.property.2
  intro he
  apply hx
  rw [he]
  have hr : M.face.SameCycle (M.face⁻¹ a) a := by
    simpa only [Perm.inv_def,Equiv.apply_symm_apply] using
      (SameCycle.rfl (f := M.face) (x := M.face⁻¹ a)).apply_right
  exact hr.symm

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/BoundaryEraseList.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D]

lemma bypassPair_consecutive (f : Perm D) {a b x : D} (ha : x ≠ a) (hb : x ≠ b)
    (hab : a ≠ b) (hn : f a = b) :
    bypassPair f a b x = if f x = a then f b else f x := by
  rw [bypassPair,bypass_away _ _ _ hb,bypass_away _ _ _ ha]
  by_cases he : f x = a
  · have hf : f b ≠ a := fun h => hb (f.injective (he.trans h.symm))
    rw [ite_eq_left he,hn,ite_eq_left rfl,bypass_away _ _ _ hab.symm,ite_eq_right hf,ite_eq_left he]
  · have hf : f x ≠ b := fun h => ha (f.injective (h.trans hn.symm))
    rw [ite_eq_right he,ite_eq_right hf,ite_eq_right he]

namespace IsBoundary
variable {f : Perm D} {xs : List D} (h : IsBoundary f xs)
include h

lemma lift {p : D → Prop} (hp : ∀ x ∈ xs, p x) (g : Perm {x // p x})
    (hg : ∀ x (hx : x ∈ xs), (g ⟨x,hp x hx⟩).val = f x) :
    IsBoundary g (xs.attachWith p hp) := by
  let ys := xs.attachWith p hp
  have hm : ys.map Subtype.val = xs := by
    simpa only [List.map_id_fun,id_eq] using (List.attachWith_map_val (f := id) hp)
  have hnodup : (ys.map Subtype.val).Nodup := by rw [hm]; exact h.nodup
  refine ⟨(List.nodup_map_iff Subtype.val_injective).mp hnodup,?_⟩
  intro x hx
  have hx' : x.val ∈ xs := (List.mem_attachWith hp x).mp hx
  apply Subtype.ext
  have hh := formPerm_map_apply Subtype.val Subtype.val_injective ys x
  rw [hm] at hh
  exact (hg x.val hx').trans ((h.turn x.val hx').trans hh)

omit h in
lemma middle_next {l r : List D} {a b : D} (h : IsBoundary f (l++a::b::r)) : f a = b := by
  have hr : (l++a::b::r) ~r (a::b::(r++l)) := by
    simpa using (List.isRotated_append : (l++a::b::r) ~r ((a::b::r)++l))
  rw [h.turn a (by simp),List.formPerm_eq_of_isRotated h.nodup hr]
  exact List.formPerm_apply_head a b (r++l) (hr.nodup_iff.mp h.nodup)

omit h [DecidableEq D] in
lemma middle_offpair {l r : List D} {a b : D} (hn : (l++a::b::r).Nodup) :
    ∀ x ∈ l++r, OffPair a b x := by
  have hh := List.nodup_append.mp hn
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact ⟨hh.2.2 x hx a (by simp),hh.2.2 x hx b (by simp)⟩
  · have ha := (List.nodup_cons.mp hh.2.1).1
    have hb := (List.nodup_cons.mp (List.nodup_cons.mp hh.2.1).2).1
    exact ⟨fun he => ha (by simp [← he,hx]),fun he => hb (he ▸ hx)⟩

omit h in
lemma erase_middle {l r : List D} {a b : D} (h : IsBoundary f (l++a::b::r)) :
    IsBoundary (bypassPair f a b) (l++r) := by
  have ho := middle_offpair h.nodup
  have hn := List.nodup_append.mp h.nodup
  have ht : (a::b::r).Nodup := hn.2.1
  have hab : a ≠ b := by
    intro he
    exact (List.nodup_cons.mp ht).1 (by simp [he])
  have hp : (l++a::b::r).formPerm a = b := by
    rw [← h.turn a (by simp)]
    exact h.middle_next
  refine ⟨List.nodup_append.mpr ⟨hn.1,ht.of_cons.of_cons,?_⟩,?_⟩
  · intro x hx y hy
    exact hn.2.2 x hx y (by simp [hy])
  · intro x hx
    have ix : x ∈ l++a::b::r := by
      rcases List.mem_append.mp hx with hx | hx
      · exact List.mem_append_left _ hx
      · simp [hx]
    rw [← bypassPair_formPerm l r a b h.nodup]
    rw [bypassPair_consecutive f (ho x hx).1 (ho x hx).2 hab h.middle_next,
      bypassPair_consecutive _ (ho x hx).1 (ho x hx).2 hab hp,
      h.turn x ix,h.turn b (by simp)]

end IsBoundary

namespace PictureMap
variable (M : PictureMap D) {l r : List D} {a b : D}

/-- The free fold deletes exactly the two consecutive entries of the literal
outside word; no cyclic rotation or word-equality surrogate is used. -/
theorem boundaryFold_boundary (h : IsBoundary M.face (l++a::b::r)) (hab : a ≠ b) :
    IsBoundary (M.boundaryFold hab h.middle_next).face
      ((l++r).attachWith (OffPair a b) (IsBoundary.middle_offpair h.nodup)) := by
  apply h.erase_middle.lift
  intro x hx
  exact congrArg Subtype.val (M.boundaryFold_face hab h.middle_next _)

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/WordPictureFold.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.WordPictures
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {A : Type*} {R : Set (Word A)} {w : Word A}
namespace WordPicture
variable (P : WordPicture R w)

/-- Free boundary cancellation lands in a new actual genus-zero diagram,
retaining every interior relator face, with all repeated side indices intact. -/
def foldAt {l r : List P.Dart} {a b : P.Dart} (he : P.outside = l++a::b::r)
    (hc : P.label a = invLetter (P.label b)) : WordPicture R ((l++r).map P.label) := by
  have hb : IsBoundary P.pairing.face (l++a::b::r) := he ▸ P.boundary
  have hab : a ≠ b := by
    have hn := (List.nodup_append.mp hb.nodup).2.1
    exact fun he => (List.nodup_cons.mp hn).1 (by simp [he])
  let M := P.pairing.boundaryFold hab hb.middle_next
  have hp := IsBoundary.middle_offpair hb.nodup
  refine {
    Dart := {x // OffPair a b x}
    pairing := M
    genusZero := P.pairing.boundaryFold_genusZero hab hb.middle_next P.genusZero
    label := P.label ∘ Subtype.val
    paired := (P.pairing.boundaryFold_respects hab hb.middle_next P.respects hc).2
    outside := (l++r).attachWith (OffPair a b) hp
    boundary := P.pairing.boundaryFold_boundary hb hab
    word := List.attachWith_map_val hp
    interior := ?_ }
  intro x hx
  have hxo : x.val ∉ P.outside := by
    intro hm
    have he' : x.val ∈ l++r := by
      rw [he] at hm
      simp only [List.mem_append,List.mem_cons] at hm ⊢
      rcases hm with hm | hm
      · exact Or.inl hm
      · rcases hm with ha | hb | hr
        · exact False.elim (x.property.1 ha)
        · exact False.elim (x.property.2 hb)
        · exact Or.inr hr
    exact hx ((List.mem_attachWith hp x).mpr he')
  obtain ⟨xs,hxs,hxm,hr⟩ := P.interior x.val hxo
  have hdis : ∀ y ∈ xs, y ∉ P.outside := by
    intro y hy hyo
    exact hxo (P.boundary.mem_of_sameCycle hyo (hxs.sameCycle hy hxm))
  have ha : a ∈ P.outside := by rw [he]; simp
  have hb' : b ∈ P.outside := by rw [he]; simp
  have hp' : ∀ y ∈ xs, OffPair a b y := by
    intro y hy
    exact ⟨fun he => hdis y hy (he ▸ ha),fun he => hdis y hy (he ▸ hb')⟩
  refine ⟨xs.attachWith (OffPair a b) hp',?_,(List.mem_attachWith hp' x).mpr hxm,?_⟩
  · apply hxs.lift hp' M.face
    intro y hy
    apply P.pairing.boundaryFold_other_face hab hb.middle_next
    intro hf
    exact hdis y hy (P.boundary.mem_of_sameCycle ha hf)
  · simpa only [Function.comp_def,List.attachWith_map_val] using hr

include P

lemma of_step {v : Word A} (h : FreeGroup.Red.Step w v) : Nonempty (WordPicture R v) := by
  cases h with
  | @not l r x b =>
    obtain ⟨ls,rs,he,hl,hrs⟩ := List.map_eq_append_iff.mp P.word
    obtain ⟨a,rs',hr,ha,hrs'⟩ := List.map_eq_cons_iff.mp hrs
    obtain ⟨b',rs'',hr',hb,hrs''⟩ := List.map_eq_cons_iff.mp hrs'
    have hout : P.outside = ls++a::b'::rs'' := by rw [he,hr,hr']
    have hc : P.label a = invLetter (P.label b') := by rw [ha,hb]; simp [invLetter]
    have H := P.foldAt hout hc
    have hw : (ls++rs'').map P.label = l++r := by rw [List.map_append,hl,hrs'']
    exact ⟨hw ▸ H⟩

lemma of_red {v : Word A} (h : FreeGroup.Red w v) : Nonempty (WordPicture R v) := by
  induction h with
  | refl => exact ⟨P⟩
  | tail h h' ih => obtain ⟨Q⟩ := ih; exact Q.of_step h'

end WordPicture

/-- Source disk producer with a freely reduced exterior: a null word admits
an actual finite genus-zero relator diagram whose literal boundary is a
reduction of that word, hence has no greater boundary length. No diagram or
planarity hypothesis is assumed. -/
theorem reduced_picture_existence {R : Set (Word A)} (w : Word A)
    (h : PresentedGroup.mk (FreeGroup.mk '' R) (FreeGroup.mk w) = 1) :
    ∃ z, FreeGroup.Red w z ∧ Nonempty (WordPicture R z) := by
  obtain ⟨v,hv,⟨P⟩⟩ := picture_existence w h
  obtain ⟨z,hvz,hwz⟩ := FreeGroup.Red.exact.mp hv
  exact ⟨z,hwz,P.of_red hvz⟩

end HyperbolicObstruction.WordPictures
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/WordPictureLiteral.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.WordPictures
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {A : Type*} {R : Set (Word A)} {w v : Word A}
namespace WordPicture

/-- Inserting a freely canceling pair is attaching a thickened edge at the
specified exterior corner, including the formerly empty exterior. -/
def insertAt (P : WordPicture R w) {l r : Word A} (he : w = l++r) (a : A × Bool) :
    WordPicture R (l++a::invLetter a::r) := by
  have P' := P.rotate l.length
  have he' : w.rotate l.length = r++l := by rw [he,List.rotate_append_length_eq]
  rw [he'] at P'
  have Q := (P'.append (freePair R a)).rotate r.length
  have he'' : ((r++l)++[a,invLetter a]).rotate r.length = l++a::invLetter a::r := by
    rw [List.append_assoc,List.rotate_append_length_eq]
    simp only [List.append_assoc,List.cons_append,List.nil_append]
  exact he'' ▸ Q

lemma of_reverse_step (P : WordPicture R v) (h : FreeGroup.Red.Step w v) :
    Nonempty (WordPicture R w) := by
  cases h with
  | @not l r x b => exact ⟨P.insertAt rfl (x,b)⟩

lemma of_reverse_red (h : FreeGroup.Red w v) :
    Nonempty (WordPicture R v) → Nonempty (WordPicture R w) := by
  induction h with
  | refl => exact id
  | tail h h' ih => rintro ⟨P⟩; exact ih (P.of_reverse_step h')

lemma of_free_eq (P : WordPicture R w) (he : FreeGroup.mk w = FreeGroup.mk v) :
    Nonempty (WordPicture R v) := by
  obtain ⟨z,hw,hv⟩ := FreeGroup.Red.exact.mp he
  exact of_reverse_red hv (P.of_red hw)

end WordPicture

/-- Literal van Kampen disk realization from the ordinary presented group.
All sides and relator boundaries are indexed; the map is genuinely finite
and genus zero. There is no disk realization, area bound, or planarity premise.
This producer handles arbitrary (not just reduced or nonempty) null words. -/
theorem literal_picture_existence {R : Set (Word A)} (w : Word A)
    (h : PresentedGroup.mk (FreeGroup.mk '' R) (FreeGroup.mk w) = 1) :
    Nonempty (WordPicture R w) := by
  obtain ⟨v,hv,⟨P⟩⟩ := picture_existence w h
  exact P.of_free_eq hv

end HyperbolicObstruction.WordPictures
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/BoundaryRotation.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
variable {D : Type*} [DecidableEq D]
lemma IsBoundary.rotate_append {p : Perm D} {l r : List D}
    (h : IsBoundary p (l++r)) : IsBoundary p (r++l) := by
  simpa only [List.rotate_append_length_eq] using h.rotate l.length

lemma IsBoundary.adjacent_rotate {p : Perm D} {xs : List D} (h : IsBoundary p xs)
    {a b : D} (ha : a ∈ xs) (hab : a ≠ b) (hp : p a = b) :
    ∃ k < xs.length, ∃ z, xs.rotate k = a::b::z := by
  obtain ⟨l,r,he⟩ := List.mem_iff_append.mp ha
  have hb : IsBoundary p ((a::r)++l) := (he ▸ h).rotate_append
  have hlen : r++l ≠ [] := by
    intro hn
    have hc := hb.turn a (by simp)
    rw [List.cons_append,hn,List.formPerm_singleton,one_apply,hp] at hc
    exact hab hc.symm
  obtain ⟨c,z,hz⟩ : ∃ c z, r++l = c::z := List.exists_cons_of_ne_nil hlen
  have hc := hb.turn a (by simp)
  rw [List.cons_append,hz,List.formPerm_apply_head _ _ _ (by simpa only [List.cons_append,hz] using hb.nodup),hp] at hc
  refine ⟨l.length,by simp [he],z,?_⟩
  rw [he,List.rotate_append_length_eq,List.cons_append,hz,hc]

end HyperbolicObstruction.PictureSwitch

namespace HyperbolicObstruction.WordPictures
namespace Homotopy
variable {A : Type*} {R : Set (Word A)} {u v : Word A} {k : ℕ}
/-- Moving the boundary basepoint is area-free for a null word; it is not
asserted that a cyclic shift represents the same free-group element. -/
lemma rotate_null (h : Homotopy R (v++u) [] k) : Homotopy R (u++v) [] k := by
  have hf : FreeGroup.mk (u++v) = FreeGroup.mk (u++(v++u)++FreeGroup.invRev u) := by
    simp only [← FreeGroup.mul_mk,← FreeGroup.inv_mk]
    group
  simpa only [Nat.zero_add] using (Homotopy.free hf).trans (h.conjugate u)
lemma unrotate_null {w : Word A} (i : ℕ) (hi : i ≤ w.length)
    (h : Homotopy R (w.rotate i) [] k) : Homotopy R w [] k := by
  rw [List.rotate_eq_drop_append_take hi] at h
  simpa only [List.take_append_drop] using h.rotate_null
end Homotopy

namespace WordPicture
open HyperbolicObstruction.PictureSwitch
variable {A : Type*} {R : Set (Word A)} {w : Word A}
variable (P : WordPicture R w)

lemma all_outside_rotate (h : ∀ x, x ∈ P.outside) (k : ℕ) :
    ∀ x, x ∈ (P.rotate k).outside := fun x => List.mem_rotate.mpr (h x)

lemma all_outside_fold {l r : List P.Dart} {a b : P.Dart}
    (he : P.outside = l++a::b::r) (hc : P.label a = invLetter (P.label b))
    (h : ∀ x, x ∈ P.outside) : ∀ x, x ∈ (P.foldAt he hc).outside := by
  intro x
  change x ∈ (l++r).attachWith (OffPair a b) _
  apply (List.mem_attachWith _ x).mpr
  have hx := h x.val
  rw [he] at hx
  simp only [List.mem_append,List.mem_cons] at hx ⊢
  rcases hx with hx | hx
  · exact Or.inl hx
  · rcases hx with ha | hb | hx
    · exact False.elim (x.property.1 ha)
    · exact False.elim (x.property.2 hb)
    · exact Or.inr hx

end WordPicture
end HyperbolicObstruction.WordPictures
end
end

section

end
end

end OAI

end
