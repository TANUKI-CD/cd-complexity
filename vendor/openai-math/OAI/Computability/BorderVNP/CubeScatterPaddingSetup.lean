-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.TransmissionTableChoices
import OAI.Computability.BorderVNP.DiagonalTallyOperandRead
import OAI.Computability.BorderVNP.RoutingISAAddress
import OAI.Computability.BorderVNP.RoutingISANativeTags
import OAI.Computability.BorderVNP.DiagonalTallyPacketBank
import OAI.Computability.BorderVNP.CellPacketGeometrySiteOrder
import OAI.Computability.BorderVNP.GeometryAdvicePrepare
import OAI.Computability.BorderVNP.CubeGroupChargeBounds
import OAI.Computability.BorderVNP.CubeScatterPaddingLayout
import OAI.Computability.BorderVNP.CubeISARowAccumDecoder
import OAI.Computability.BorderVNP.CubeSharedRowsEmission

-- OAI/Computability/BorderVNP/RoutingISACubeConstants.lean
section

/-! # The cube recipe and table-position literals used by the signed evaluator

The finite identity fixes the order of summands, vertices and input digits.
The two arrays below contain only relative addresses and integer position
numbers. Their contents can be synthesized by a finite sequence of ordinary
word instructions independently of the input length.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeConstants

open VPVNP.BurstRAM VPVNP.MotifBase Cube Cube.Tally
open DiagonalTallyPacketEmit

variable {n b h K s : ℕ}

/-- Number of words in the flattened selector, vertex and digit recipe table. -/
noncomputable def recipeCount (n b h K s : ℕ) : ℕ :=
  Fintype.card (Selector n K h)*Fintype.card (Vertex (n+1))*argumentWidth n b h K s

/-- The row-major address of a fixed recipe digit. -/
noncomputable def recipeIndex (u : Selector n K h) (v : Vertex (n+1))
    (i : Fin (argumentWidth n b h K s)) : Fin (recipeCount n b h K s) :=
  finProdFinEquiv (finProdFinEquiv (selectorOrder n K h u,vertexOrder (n+1) v),i)

/-- The numeric address agrees with the addressing of the native recipe emitter. -/
theorem recipeIndex_val (u : Selector n K h) (v : Vertex (n+1)) (i : Fin (argumentWidth n b h K s)) :
    (recipeIndex u v i).val =
      ((selectorOrder n K h u).val * Fintype.card (Vertex (n+1))+(vertexOrder _ v).val)*
        argumentWidth n b h K s+i.val := by
  change i.val+argumentWidth n b h K s*((vertexOrder _ v).val+
    Fintype.card (Vertex (n+1))*(selectorOrder n K h u).val) = _
  ring

/-- Decode the static row number and emit the relative reference used in this digit. -/
noncomputable def recipeWord (n b h K s : ℕ) (i : Fin (recipeCount n b h K s)) : ℕ :=
  let (uv,j) := (finProdFinEquiv : _ × Fin (argumentWidth n b h K s) ≃ _).symm i
  let (a,c) := (finProdFinEquiv : Fin (Fintype.card (Selector n K h)) × Fin (Fintype.card (Vertex (n+1))) ≃ _).symm uv
  let u := (selectorOrder n K h).symm a
  let v := (vertexOrder (n+1)).symm c
  ((recipe u v b s)[j.val]'(by rw [recipe_length]; exact j.isLt)).code

/-- The full fixed address recipes, in the exact packed order of the ISA. -/
noncomputable def recipes (n b h K s : ℕ) : List ℕ := List.ofFn (recipeWord n b h K s)

/-- Each fixed native lookup retrieves the specified relative address code. -/
theorem recipeWord_at (u : Selector n K h) (v : Vertex (n+1))
    (i : Fin (argumentWidth n b h K s)) :
    recipeWord n b h K s (recipeIndex u v i) =
      ((recipe u v b s)[i.val]'(by rw [recipe_length]; exact i.isLt)).code := by
  simp [recipeWord,recipeIndex]

/-- Integer table-position number at every possible encoded Boolean input. -/
noncomputable def ids (id : TableEntry n b h K s → ℕ) : List ℕ :=
  List.ofFn fun k : Fin (2^argumentWidth n b h K s) ↦
    idTable (selectorOrder n K h) (vertexOrder (n+1)) id k.val

/-- The fixed code installs the literal zero and one and both complete finite
cube tables into the arrays addressed by the true primary frame. -/
noncomputable def install (id : TableEntry n b h K s → ℕ) : Code := .block [
  Constants.atField 81 [0],Constants.atField 82 [1],
  Constants.atField 79 (recipes n b h K s),Constants.atField 47 (ids id)]

/-- Memory following the four finite tables, without any preloaded value assumptions. -/
noncomputable def image (f : Frame) (idBase : ℕ) (id : TableEntry n b h K s → ℕ)
    (old : ℕ → ℕ) : ℕ → ℕ :=
  Constants.image idBase (ids id) (Constants.image f.recipes (recipes n b h K s)
    (Constants.image f.oneAddr [1] (Constants.image f.zeroAddr [0] old)))

/-- Consecutive disjoint placement after all primary frame words. -/
structure Fits (f : Frame) (w base idBase : ℕ) (id : TableEntry n b h K s → ℕ) : Prop where
  /-- The immutable frame precedes both literal words. -/
  frame : base+112 ≤ f.zeroAddr
  /-- Separate Boolean constants. -/
  zero : f.zeroAddr < f.oneAddr
  /-- Recipes begin after the literal one. -/
  one : f.oneAddr < f.recipes
  /-- Table numbers begin after the fixed recipes. -/
  recipesRoom : f.recipes+(recipes n b h K s).length ≤ idBase
  /-- Last cursor fits. -/
  idsRoom : idBase+(ids id).length < 2^w
  /-- Each fixed recipe code is representable at this word width. -/
  recipeWords : ∀ x ∈ recipes n b h K s, x < 2^w
  /-- Each fixed scalar position number is representable. -/
  idWords : ∀ x ∈ ids id, x < 2^w

/-- The four fixed data arrays satisfy exactly the requirements of the native
lookup on a cube vertex. -/
theorem image_values (f : Frame) {w base idBase : ℕ} (id : TableEntry n b h K s → ℕ)
    (old : ℕ → ℕ) (fit : Fits f w base idBase id)
    (width : f.width=argumentWidth n b h K s) (verts : f.vertices=Fintype.card (Vertex (n+1))) :
    f.recipeAt (image f idBase id old) n b h K s ∧
    (∀ j<2^argumentWidth n b h K s, image f idBase id old (idBase+j) =
      idTable (selectorOrder n K h) (vertexOrder (n+1)) id j) ∧
    image f idBase id old f.zeroAddr=0 ∧ image f idBase id old f.oneAddr=1 := by
  let m₀ := Constants.image f.zeroAddr [0] old
  let m₁ := Constants.image f.oneAddr [1] m₀
  let mr := Constants.image f.recipes (recipes n b h K s) m₁
  have before (a : ℕ) (ha : a < f.recipes) : image f idBase id old a = m₁ a := by
    have hr := fit.recipesRoom
    exact (Constants.image_outside _ _ mr _ (Or.inl (by omega))).trans
      (Constants.image_outside _ _ m₁ _ (Or.inl ha))
  refine ⟨⟨width,verts,?_⟩,?_,?_,?_⟩
  · intro u v j hj
    let k := recipeIndex u v (b := b) (s := s) ⟨j,(recipe_length u v b s) ▸ hj⟩
    have hi : k.val < (recipes n b h K s).length := by simpa only [recipes,List.length_ofFn] using k.isLt
    have eq := Constants.image_at f.recipes (recipes n b h K s) m₁ ⟨k.val,hi⟩
    change mr (f.recipes+k.val) = _ at eq
    have keep := Constants.image_outside idBase (ids id) mr (f.recipes+k.val)
      (Or.inl (by have := fit.recipesRoom; omega))
    rw [verts,width,Nat.add_assoc f.recipes _ j,← recipeIndex_val u v (b := b) (s := s) ⟨j,(recipe_length u v b s) ▸ hj⟩]
    exact keep.trans (eq.trans (by simpa only [recipes,List.getElem_ofFn] using recipeWord_at u v ⟨j,_⟩))
  · intro j hj
    have hi : j < (ids id).length := by simpa only [ids,List.length_ofFn] using hj
    exact (Constants.image_at idBase (ids id) mr ⟨j,hi⟩).trans (by simp only [ids,List.getElem_ofFn])
  · rw [before _ (fit.zero.trans fit.one),show m₁ f.zeroAddr=m₀ f.zeroAddr from
      Constants.image_outside _ _ _ _ (.inl fit.zero)]
    exact Function.update_self ..
  · rw [before _ fit.one]
    exact Function.update_self ..

end RoutingISA.CubeConstants

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISACubeConstantRun.lean
section

/-! # Native installation of the cube lookup operands -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Constants

/-- Loading a static binary word uses only unsigned returning operations. -/
theorem literal_unsigned (ds : List Bool) : (literal ds).unsigned = true ∧
    (literal ds).withoutAccept = true := by
  induction ds with
  | nil => exact ⟨rfl,rfl⟩
  | cons b bs ih => cases b <;> simp [literal,Code.unsigned,Code.withoutAccept,ih.1,ih.2]

/-- Installing any fixed table takes only unsigned ordinary word instructions
and always uses the enclosing table's final continuation. -/
theorem atField_unsigned (field : VPVNP.BurstRAM.Word 8) (xs : List ℕ) :
    (atField field xs).unsigned = true ∧ (atField field xs).withoutAccept = true := by
  have loop : (emitWords xs).unsigned = true ∧ (emitWords xs).withoutAccept = true := by
    induction xs with
    | nil => exact ⟨rfl,rfl⟩
    | cons a as ih => simp [emitWords,emitWord,Code.unsigned,Code.withoutAccept,
        (literal_unsigned (digits a)).1,(literal_unsigned (digits a)).2,ih.1,ih.2]
  simpa only [atField,readFrame,Code.block,Code.unsigned,Code.withoutAccept,Bool.true_and] using loop

end RoutingISA.Constants

namespace RoutingISA.CubeConstants

open VPVNP.BurstRAM Cube Cube.Tally DiagonalTallyPacketEmit

variable {n b h K s w : ℕ}

/-- Four real frame pointers designate the fixed lookup constants. -/
def Fields (f : Frame) (base idBase : ℕ) (mem : ℕ → ℕ) : Prop :=
  mem (base+81)=f.zeroAddr ∧ mem (base+82)=f.oneAddr ∧ mem (base+79)=f.recipes ∧ mem (base+47)=idBase

private theorem after_run (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (field : Word 8) (xs : List ℕ) (p : ℕ) (old : ℕ → ℕ) (st : Bank w) (m : Memory w)
    (actual : readings m=old) (hf : readings pub 0+field.val<2^w) (hp : old (readings pub 0+field.val)=p)
    (hw : 1<2^w) (room : p+xs.length<2^w) (values : ∀ x∈xs,x<2^w) :
    BoundedRun pub mac (Constants.atField field xs) st m (Constants.atField field xs).slots
      (fun z ↦ z.mem=Constants.image p xs old) :=
  (Constants.atField_run pub mac st m field xs p hf (actual ▸ hp) hw room values).mono le_rfl
    (fun z hz ↦ by rwa [actual] at hz)

/-- All four constant arrays are produced by actual ordinary instructions at
the announced addresses. The complete cost is bounded by the size of this
fixed fragment, which depends only on the chosen cube identity. -/
theorem install_run (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (st : Bank w) (m : Memory w)
    (f : Frame) (idBase : ℕ) (id : TableEntry n b h K s → ℕ)
    (fit : Fits f w (readings pub 0) idBase id) (fields : Fields f (readings pub 0) idBase (readings m)) :
    BoundedRun pub mac (install id) st m (install id).slots (fun z ↦ z.mem=image f idBase id (readings m)) := by
  let base := readings pub 0
  let orig := readings m
  let m₀ := Constants.image f.zeroAddr [0] orig
  let m₁ := Constants.image f.oneAddr [1] m₀
  let mr := Constants.image f.recipes (recipes n b h K s) m₁
  obtain ⟨zAddr,oAddr,rAddr,iAddr⟩ := fields
  have fb : base+112 ≤ f.zeroAddr := fit.frame
  have zo := fit.zero
  have ore := fit.one
  have ri := fit.recipesRoom
  have iw := fit.idsRoom
  have hw : 1 < 2^w := by omega
  have frame₀ (j : ℕ) (hj : j ≤ 111) : m₀ (base+j)=orig (base+j) :=
    Constants.image_outside _ _ _ _ (.inl (by omega))
  have frame₁ (j : ℕ) (hj : j ≤ 111) : m₁ (base+j)=orig (base+j) :=
    (Constants.image_outside _ _ _ _ (.inl (by omega))).trans (frame₀ j hj)
  have frameR (j : ℕ) (hj : j ≤ 111) : mr (base+j)=orig (base+j) :=
    (Constants.image_outside _ _ _ _ (.inl (by omega))).trans (frame₁ j hj)
  have addr (j : Word 8) (h : j.val ≤ 111) : readings pub 0+j.val < 2^w := by change base+j.val<_; omega
  have h₀ := after_run pub mac 81 [0] f.zeroAddr orig st m rfl (addr _ (by decide)) zAddr hw
    (by simp; omega) (by simp)
  have h₁ (u : Bank w) (mu : Memory w) (hm : readings mu=m₀) :=
    after_run pub mac 82 [1] f.oneAddr m₀ u mu hm (addr _ (by decide)) ((frame₀ 82 (by decide)).trans oAddr)
      hw (by simp; omega) (by simpa using hw)
  have hr (u : Bank w) (mu : Memory w) (hm : readings mu=m₁) :=
    after_run pub mac 79 (recipes n b h K s) f.recipes m₁ u mu hm (addr _ (by decide))
      ((frame₁ 79 (by decide)).trans rAddr) hw (by omega) fit.recipeWords
  have hi (u : Bank w) (mu : Memory w) (hm : readings mu=mr) :=
    after_run pub mac 47 (ids id) idBase mr u mu hm (addr _ (by decide)) ((frameR 47 (by decide)).trans iAddr)
      hw iw fit.idWords
  exact h₀.seq (fun u mu hu ↦ (h₁ u mu hu).seq fun v mv hv ↦ (hr v mv hv).seq hi)

/-- The fixed initialization adds neither choices, signs, nor an early accept. -/
theorem install_unsigned (id : TableEntry n b h K s → ℕ) : (install id).unsigned=true ∧
    (install id).withoutAccept=true := by
  have t₀ := Constants.atField_unsigned 81 [0]
  have t₁ := Constants.atField_unsigned 82 [1]
  have tr := Constants.atField_unsigned 79 (recipes n b h K s)
  have ti := Constants.atField_unsigned 47 (ids id)
  simp only [install,Code.block,Code.unsigned,Code.withoutAccept,t₀.1,t₀.2,t₁.1,t₁.2,tr.1,tr.2,ti.1,ti.2,
    Bool.and_self,and_self]

end RoutingISA.CubeConstants

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAOwnedRowSetupLiterals.lean
section

/-! # Literal packet parameters for the owned row iterator -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedRowSetup

open VPVNP.BurstRAM Cube Cube.Tally Constants

/-- Install the selector bit width, number of selectors and packet bank stride. -/
def parameters (n b h K s : ℕ) : Code := .block [
  .constant 57 1, literal (digits (selectorWidth n K h)), .copy 8 58,
  literal (digits (Fintype.card (Selector n K h))), .copy 9 58,
  literal (digits (bankWidth n b h K s)), .copy 16 58]

/-- The fixed parameters are synthesized by deterministic ordinary instructions. -/
theorem parameters_deterministic (n b h K s : ℕ) : (parameters n b h K s).deterministic = true := by
  have det (bits : List Bool) : (literal bits).deterministic = true := by
    induction bits with
    | nil => rfl
    | cons bit bits ih => cases bit <;> simp [literal, Code.deterministic, ih]
  simp [parameters, Code.block, Code.deterministic, det]

/-- Literal synthesis preserves the sign and consumes no branch choices. -/
theorem parameters_unsigned (n b h K s : ℕ) : (parameters n b h K s).unsigned = true := by
  simp [parameters, Code.block, Code.unsigned, (literal_unsigned _).1]

/-- Native synthesis supplies the three packet parameters, retaining all other
caller registers outside the two synthesis registers and preserving memory. -/
theorem parameters_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (n b h K s : ℕ)
    (widthFit : selectorWidth n K h < 2^w) (countFit : Fintype.card (Selector n K h) < 2^w)
    (strideFit : bankWidth n b h K s < 2^w) (hw : 1 < 2^w) :
    BoundedRun pub mac (parameters n b h K s) r m (parameters n b h K s).slots (fun z =>
      z.reg 8 = selectorWidth n K h ∧ z.reg 9 = Fintype.card (Selector n K h) ∧
      z.reg 16 = bankWidth n b h K s ∧
      (∀ j : Reg, j ≠ 8 → j ≠ 9 → j ≠ 16 → j ≠ 57 → j ≠ 58 → z.reg j = readings r j) ∧
      z.mem = readings m) := by
  simp at countFit
  have safe (x : ℕ) (z : NatState) (one : z.reg 57 = 1) (room : x < 2^w) :=
    (literal_word_effect x w (readings pub) z one room).1
  have value (x : ℕ) (z : NatState) (one : z.reg 57 = 1) (room : x < 2^w) :=
    (literal_word_effect x w (readings pub) z one room).2
  apply (Code.runFixed _ pub mac r m ?_).mono le_rfl
  · rintro _ rfl
    simp (config := {decide := true}) [parameters, Code.block, Code.fixedEval, Code.evalNat,
      NatState.ofWords, value, widthFit, countFit, strideFit]
    intro j h8 h9 h16 h57 h58
    simp [h8, h9, h16, h57, h58]
  · simp (config := {decide := true}) [parameters, Code.block, Code.fixedSafe, Code.safeReadOnly,
      Code.fixedEval, Code.evalNat, NatState.ofWords, value, safe, widthFit, countFit, strideFit, hw]

end RoutingISA.OwnedRowSetup

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISACubeConstantArena.lean
section

/-! # Placing the fixed cube lookup tables outside all routed input banks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeConstants

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally DiagonalTallyPacketEmit

variable {n b h K s w : ℕ}

/-- Installing the fixed tables leaves every other input or scratch address intact. -/
theorem image_outside (f : Frame) (idBase : ℕ) (id : TableEntry n b h K s → ℕ) (old : ℕ → ℕ)
    (a : ℕ) (zero : a≠f.zeroAddr) (one : a≠f.oneAddr)
    (recipe : a<f.recipes ∨ f.recipes+(recipes n b h K s).length ≤ a)
    (numbers : a < idBase ∨ idBase+(ids id).length ≤ a) : image f idBase id old a = old a := by
  unfold image
  rw [Constants.image_outside _ _ _ _ numbers,Constants.image_outside _ _ _ _ recipe,
    Constants.image_outside _ _ _ _ (show a<f.oneAddr ∨ f.oneAddr+[1].length ≤ a by simp; omega),
    Constants.image_outside _ _ _ _ (show a<f.zeroAddr ∨ f.zeroAddr+[0].length ≤ a by simp; omega)]

/-- A routed bit held below the cube-constant arena survives the constant
initializer between transmission and the owned-group traversal. -/
theorem image_before (f : Frame) (idBase : ℕ) (id : TableEntry n b h K s → ℕ)
    (old : ℕ → ℕ) {base : ℕ} (fit : Fits f w base idBase id) (a : ℕ) (ha : a<f.zeroAddr) :
    image f idBase id old a = old a := by
  have h₁ := fit.zero
  have h₂ := fit.one
  have h₃ := fit.recipesRoom
  exact image_outside f idBase id old a (by omega) (by omega) (.inl (by omega)) (.inl (by omega))

/-- Four contiguous banks, followed by the first free word, with no padding
proportional to the processor length. -/
noncomputable def idBase (fresh n b h K s : ℕ) := fresh+2+(recipes n b h K s).length

/-- One-past address of all immutable finite cube tables. -/
noncomputable def arenaEnd (fresh : ℕ) (id : TableEntry n b h K s → ℕ) :=
  idBase fresh n b h K s+(ids id).length

/-- Preserve the dynamic descriptors and triples and set the fixed operands
to the actual chosen contiguous ranges. -/
noncomputable def inArena (f : Frame) (fresh n b h K s : ℕ) : Frame :=
  { f with
    zeroAddr := fresh
    oneAddr := fresh+1
    recipes := fresh+2
    width := argumentWidth n b h K s
    vertices := Fintype.card (Vertex (n+1)) }

/-- An input-length-independent bound on every immediate table value. -/
noncomputable def valueBound (id : TableEntry n b h K s → ℕ) :=
  (recipes n b h K s).sum+(ids id).sum

private theorem le_sum {x : ℕ} {xs : List ℕ} (hx : x ∈ xs) : x ≤ xs.sum := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    rw [List.mem_cons] at hx
    rw [List.sum_cons]
    rcases hx with rfl | hx
    · omega
    · exact (ih hx).trans (Nat.le_add_left _ _)

/-- The whole native installer fits once its end address and its fixed finite
maximum fit. The threshold on values is independent of processor length. -/
theorem inArena_fits (f : Frame) (fresh base : ℕ) (id : TableEntry n b h K s → ℕ)
    (frame : base+112 ≤ fresh) (address : arenaEnd fresh id < 2^w)
    (values : valueBound id < 2^w) :
    Fits (inArena f fresh n b h K s) w base (idBase fresh n b h K s) id := by
  refine ⟨frame,by simp [inArena],by simp [inArena],le_rfl,address,?_,?_⟩
  · intro x hx
    exact ((le_sum hx).trans (Nat.le_add_right _ _)).trans_lt values
  · intro x hx
    exact ((le_sum hx).trans (Nat.le_add_left _ _)).trans_lt values

end RoutingISA.CubeConstants

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyPacketResult.lean
section

/-! # Producing the actual cube gadget IDs from the physical packet assignments -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyPacketEmit

open VPVNP.BurstRAM RoutingISA Cube Cube.Tally DiagonalTallyPacket

variable {w n b h K s D : ℕ}

/-- The two linked finite programs first generate local physical references and then
read each vertex's selected gadget ID. -/
def producePacketIDs : Code := .seq emitReferences packetLookup

private theorem supplied_ofFn {N : ℕ} (m : Memory w) (table limit p : ℕ) (r : Fin N → Request)
    (hf : ∀ i, p+2*i.val+2 ≤ limit ∧ (r i).start+(r i).digits.length ≤ limit ∧
      (∀ d ∈ (r i).digits, d.1<limit) ∧ table+(r i).index<limit ∧ (r i).resident m (p+2*i.val)) :
    supplied m table limit p (List.ofFn r) := by
  induction N generalizing p with
  | zero => simp [supplied]
  | succ N ih =>
    rw [List.ofFn_succ]
    have h0 := hf 0
    simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero] at h0
    refine ⟨h0.1,h0.2.1,h0.2.2.1,h0.2.2.2.1,h0.2.2.2.2,ih (p+2) (fun i => r i.succ) ?_⟩
    intro i
    have hh := hf i.succ
    simpa only [Fin.val_succ,Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh

private theorem selectedWords_after (m : Memory w) (dst a : ℕ) (xs : List (Word w))
    (ha : dst+xs.length ≤ a) : selectedWords m dst xs a=m a := by
  induction xs generalizing m dst with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons] at ha
    rw [selectedWords,ih _ _ (by omega),Function.update_of_ne (by omega)]

private theorem written_after (base : ℕ) (val orig : ℕ → ℕ) (len a : ℕ) (h : base+len ≤ a) :
    written base val orig len a=orig a := by
  rw [written,ite_eq_right (by omega)]

/-- End-to-end register-level execution with the full writable address interval bounded on the current team's triples. Each output ID
is the lookup on the actual selector, vertex, attached ends and incident supply words.
The constant finite tables are common to all packets. -/
theorem producePacketIDs_runs_separated (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : Bank w)
    (m : Memory w) (f : Frame) (visits : Fin f.count → Visit n b h K s)
    (id : TableEntry n b h K s → ℕ) (table dst D : ℕ)
    (hr : f.resident (readings pub) (readings m)) (fit : f.Fits (readings m) w (pub 0).val)
    (hRecipe : f.recipeAt (readings m) n b h K s)
    (hTriples : ∀ i, (visits i).tripleAt (readings m) (f.triples+3*i.val))
    (hBanks : ∀ i, VertexAt m (visits i).base (visits i).selector (visits i).vertex (visits i).ends (visits i).supply)
    (hz : (m f.zeroAddr).val=0) (ho : (m f.oneAddr).val=1)
    (below : ∀ i, ∀ r ∈ recipe (visits i).selector (visits i).vertex b s,
      r.address (visits i).base f.zeroAddr f.oneAddr<f.descriptors)
    (h47 : (m ((pub 0).val+47)).val=table) (h71 : (m ((pub 0).val+71)).val=dst)
    (hTable : ∀ k < 2^argumentWidth n b h K s,
      (m (table+k)).val=idTable (selectorOrder n K h) (vertexOrder _) id k)
    (tableFit : table+2^argumentWidth n b h K s ≤ f.descriptors)
    (separate : f.refs+f.count*f.width ≤ dst) (room : dst+f.count < 2^w) :
    ∃ es t m', Runs pub mac producePacketIDs bank m es t m' ∧
      traceCost es ≤ DiagonalTallyPacketEmit.setup.slots + DiagonalTallyPacket.setup.slots + 4 +
        f.count*(2*(descStep.slots+1)+11) + (f.count*f.width)*(refStep.slots+1+8) ∧
      (∀ i : Fin f.count, (m' (dst+i.val)).val = id ((visits i).entry D)) ∧
      (∀ a, a<f.descriptors ∨ dst+f.count ≤ a → m' a = m a) ∧
      (∀ e ∈ es, e.choices = [] ∧ e.sign = .plus ∧ e.action.extra = 0) := by
  obtain ⟨a,t,mt,ra,ha,image,_⟩ := emitReferences_runs pub mac bank m f hr fit
  let rq (i : Fin f.count) := (visits i).request f (readings m) i.val
  let rs := List.ofFn rq
  have hlen : rs.length=f.count := List.length_ofFn
  have widths (i : Fin f.count) : (rq i).digits.length=f.width := by
    simp [rq,Visit.request,recipe_length,← hRecipe.1]
  have total : (rs.map fun r => r.digits.length).sum=f.count*f.width := by
    simp [rs,List.map_ofFn,Function.comp_def,widths,List.ofFn_const]
  have hd := fit.outputs
  have hFrame := fit.frameBefore
  have hpre (i : ℕ) (hi : i<f.descriptors) : mt i=m i := by
    apply Fin.ext
    change readings mt i = readings m i
    rw [image,f.image_before _ (by omega) _ hi]
  obtain ⟨hcount,_,_,_,hdesc,_,_,_,_⟩ := hr
  have frame : DiagonalTallyPacket.frameAt pub mt f.descriptors dst table rs.length := by
    rw [hlen]
    refine ⟨?_,?_,?_,?_⟩
    all_goals rwa [hpre _ (by omega)]
  have allRows := supplied_ofFn mt table dst f.descriptors rq (by
    intro i
    have hblock := Nat.mul_le_mul_right f.width i.isLt
    rw [Nat.succ_mul] at hblock
    have hidx := (visits i).request_index f m i.val (hBanks i) hz ho D
    have bound := lookupIndex_lt ((visits i).entry D)
    refine ⟨by have := i.isLt; omega,?_,?_,?_,?_⟩
    · rw [widths]; change f.refs+i.val*f.width+f.width ≤ dst; omega
    · intro d hm
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
      exact (below i r hr).trans_le (by omega)
    · change table+((visits i).request f (readings m) i.val).index < dst
      rw [hidx]; omega
    · exact (visits i).resident_after_emit f m mt i.val i.isLt hRecipe (hTriples i) (hBanks i)
        hz ho (below i) hd image)
  obtain ⟨btrace,z,rb,hb,_⟩ := packetLookup_runs pub mac t mt rs f.descriptors dst table dst frame allRows
    le_rfl (by omega) (by rw [hlen]; omega) (by rwa [hlen])
  have run := ra.seq rb
  refine ⟨_,_,_,run,?_,?_,?_,DiagonalTallyRAM.ordinary_run (show DiagonalTallyRAM.ordinary producePacketIDs = true by decide) run⟩
  · rw [show traceCost (a++btrace) = traceCost a+traceCost btrace from VPVNP.RAMBuckets.cost_append ..]
    rw [hlen,total] at hb
    nlinarith only [ha,hb]
  · intro i
    have hi : i.val < (rs.map fun r => mt (table+r.index)).length := by simp [hlen]
    rw [selectedWords_at _ _ _ _ hi,List.getElem_map]
    have he : rs[i.val] = rq i := List.getElem_ofFn ..
    rw [he]
    have hidx := (visits i).request_index f m i.val (hBanks i) hz ho D
    change (mt (table+((visits i).request f (readings m) i.val).index)).val=_
    rw [hidx,hpre _ (by have := lookupIndex_lt ((visits i).entry D); omega),
      hTable _ (lookupIndex_lt ((visits i).entry D)),← lookupDigits_index,idTable_lookup]
  · intro p hp
    rcases hp with before | after
    · rw [selectedWords_before _ _ _ _ (by omega),hpre p before]
    · rw [selectedWords_after _ _ _ _ (by simpa [hlen] using after)]
      apply Fin.ext
      change readings mt p=readings m p
      rw [image,Frame.image,written_after _ _ _ _ _ (by omega),written_after _ _ _ _ _ (by omega)]


/-- End-to-end register-level execution on the current team's triples. Each output ID
is the lookup on the actual selector, vertex, attached ends and incident supply words.
The constant finite tables are common to all packets. -/
theorem producePacketIDs_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : Bank w)
    (m : Memory w) (f : Frame) (visits : Fin f.count → Visit n b h K s)
    (id : TableEntry n b h K s → ℕ) (table dst D : ℕ)
    (hr : f.resident (readings pub) (readings m)) (fit : f.Fits (readings m) w (pub 0).val)
    (hRecipe : f.recipeAt (readings m) n b h K s)
    (hTriples : ∀ i, (visits i).tripleAt (readings m) (f.triples+3*i.val))
    (hBanks : ∀ i, VertexAt m (visits i).base (visits i).selector (visits i).vertex (visits i).ends (visits i).supply)
    (hz : (m f.zeroAddr).val=0) (ho : (m f.oneAddr).val=1)
    (below : ∀ i, ∀ r ∈ recipe (visits i).selector (visits i).vertex b s,
      r.address (visits i).base f.zeroAddr f.oneAddr<f.descriptors)
    (h47 : (m ((pub 0).val+47)).val=table) (h71 : (m ((pub 0).val+71)).val=dst)
    (hTable : ∀ k < 2^argumentWidth n b h K s,
      (m (table+k)).val=idTable (selectorOrder n K h) (vertexOrder _) id k)
    (tableFit : table+2^argumentWidth n b h K s ≤ f.descriptors)
    (separate : f.refs+f.count*f.width ≤ dst) (room : dst+f.count < 2^w) :
    ∃ es t m', Runs pub mac producePacketIDs bank m es t m' ∧
      traceCost es ≤ DiagonalTallyPacketEmit.setup.slots + DiagonalTallyPacket.setup.slots + 4 +
        f.count*(2*(descStep.slots+1)+11) + (f.count*f.width)*(refStep.slots+1+8) ∧
      (∀ i : Fin f.count, (m' (dst+i.val)).val = id ((visits i).entry D)) ∧
      (∀ a < f.descriptors, m' a = m a) ∧
      (∀ e ∈ es, e.choices = [] ∧ e.sign = .plus ∧ e.action.extra = 0) := by
  obtain ⟨es,t,m',run,cost,vals,keep,trace⟩ := producePacketIDs_runs_separated pub mac bank m f visits
    id table dst D hr fit hRecipe hTriples hBanks hz ho below h47 h71 hTable tableFit separate room
  exact ⟨es,t,m',run,cost,vals,fun a ha => keep a (.inl ha),trace⟩

end DiagonalTallyPacketEmit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAOwnedVertexWriter.lean
section

/-! # Writing the local packet-vertex reference directory

Each incident group processes its own half of the packet vertices. The native
loop writes three words per vertex: the packet bit-bank base, the selected term
ordinal, and the canonical physical vertex ordinal. It visits each local rank
once and writes exactly three words without touching the packet bit bank.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedVertex

open Cube Cube.Physical Cube.Physical.VertexIndex VPVNP.BurstRAM

/-- Initialize the local rank and the three small arithmetic constants. -/
def setup : Code := .block [.constant 53 0, .constant 54 1, .constant 55 2, .constant 56 3]

/-- Emit one owned vertex triple. Input registers 24, 43, 44, 45, 46, 47
hold the packet base, selector, binary place, fixed bit, local count, and
directory base. The running local rank is register 53. -/
def body : Code := .block [
  .binary .div 50 53 44, .binary .mul 50 55 50, .binary .add 50 50 45,
  .binary .mul 50 44 50, .binary .mod 51 53 44, .binary .add 50 50 51,
  .binary .mul 51 56 53, .binary .add 51 47 51, .store 51 24, .binary .add 51 51 54,
  .store 51 43, .binary .add 51 51 54, .store 51 50, .binary .add 53 53 54]

/-- Complete sparse directory pass for one packet incident at one local grouping symbol. -/
def pass : Code := .seq setup (.whileLt 53 46 body)

/-- Resulting shared memory after a prefix of the local ranks. -/
def image (base packet selector scale bit : ℕ) (before : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => before
  | k+1 => Function.update (Function.update (Function.update
      (image base packet selector scale bit before k) (base+3*k) packet) (base+3*k+1) selector)
      (base+3*k+2) (insertBit scale bit k)

/-- Every triple in a written prefix contains precisely its declared packet base,
selector ordinal, and the inserted physical vertex index. -/
theorem image_at {k j : ℕ} (hj : j < k) (base packet selector scale bit : ℕ) (before : ℕ → ℕ) :
    let m := image base packet selector scale bit before k
    m (base+3*j) = packet ∧ m (base+3*j+1) = selector ∧ m (base+3*j+2) = insertBit scale bit j := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : j = k
    · subst j
      simp [image, Function.update_of_ne]
    · have hj' : j < k := by omega
      simpa only [image, Function.update_of_ne (show base+3*j ≠ base+3*k+2 by omega),
        Function.update_of_ne (show base+3*j ≠ base+3*k+1 by omega),
        Function.update_of_ne (show base+3*j ≠ base+3*k by omega),
        Function.update_of_ne (show base+3*j+1 ≠ base+3*k+2 by omega),
        Function.update_of_ne (show base+3*j+1 ≠ base+3*k+1 by omega),
        Function.update_of_ne (show base+3*j+1 ≠ base+3*k by omega),
        Function.update_of_ne (show base+3*j+2 ≠ base+3*k+2 by omega),
        Function.update_of_ne (show base+3*j+2 ≠ base+3*k+1 by omega),
        Function.update_of_ne (show base+3*j+2 ≠ base+3*k by omega)] using ih hj'

/-- Words outside the output triple array retain their initial contents. -/
theorem image_outside (base packet selector scale bit : ℕ) (before : ℕ → ℕ) (k x : ℕ)
    (hx : x < base ∨ base+3*k ≤ x) : image base packet selector scale bit before k x = before x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simpa only [image, Function.update_of_ne (show x ≠ base+3*k+2 by omega),
      Function.update_of_ne (show x ≠ base+3*k+1 by omega),
      Function.update_of_ne (show x ≠ base+3*k by omega)] using ih (by omega)

variable {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)

/-- The native word loop computes the precise memory image in linear local
vertex time. The loop counter bound is half the cube, independent of how many
packets other groups own. -/
theorem pass_run {n : ℕ} (i : Fin (n+1)) (bit : Bool) (s : Bank w) (m : Memory w)
    (scale : (s 44).val = 2^i.val) (digit : (s 45).val = bit.toNat)
    (count : (s 46).val = 2^n) (capacity : (s 47).val + 3*2^n ≤ 2^w)
    (indices : 2^(n+1) ≤ 2^w) (small : 3 < 2^w) :
    BoundedRun pub macros pass s m (15*2^n+5) fun z =>
      z.mem = image (s 47).val (s 24).val (s 43).val (2^i.val) bit.toNat (readings m) (2^n) ∧
      ∀ r : Reg, r.val < 50 → z.reg r = (s r).val := by
  let pre (k : ℕ) (z : NatState) := (∀ r : Reg, r.val < 50 → z.reg r = (s r).val) ∧
    z.reg 53 = k ∧ z.reg 54 = 1 ∧ z.reg 55 = 2 ∧ z.reg 56 = 3 ∧
    z.mem = image (s 47).val (s 24).val (s 43).val (2^i.val) bit.toNat (readings m) k
  have regs (k : ℕ) (z : NatState) (hz : pre k z) : z.reg 53 = k ∧ z.reg 46 = 2^n :=
    ⟨hz.2.1, (hz.1 46 (by decide)).trans count⟩
  have step (k : ℕ) (hk : k < 2^n) (u : Bank w) (mm : Memory w) (hp : pre k (.ofWords u mm)) :
      BoundedRun pub macros body u mm 14 (pre (k+1)) := by
    let st := NatState.ofWords u mm
    rcases hp with ⟨hr,r53,r54,r55,r56,mem⟩
    have r24 := hr 24 (by decide); have r43 := hr 43 (by decide); have r47 := hr 47 (by decide)
    have r44 := (hr 44 (by decide)).trans scale; have r45 := (hr 45 (by decide)).trans digit
    have hscale : 0 < 2^i.val := pow_pos (by decide) _
    have hindex := (VertexIndex.insert_lt i bit ⟨k,hk⟩).trans_le indices
    change 2^i.val*(2*(k/2^i.val)+bit.toNat)+k%2^i.val < 2^w at hindex
    have hmul : 2*(k/2^i.val)+bit.toNat ≤ 2^i.val*(2*(k/2^i.val)+bit.toNat) :=
      Nat.le_mul_of_pos_left _ hscale
    have safe : body.fixedSafe w (readings pub) st := by
      simp (config := {decide := true}) [body, Code.block, Code.fixedSafe, Code.fixedEval,
        Code.evalNat, Code.safeReadOnly, addressOpFits, addressOp, st,
        r44,r45,r47,r53,r54,r55,r56, hscale]
      omega
    apply (body.runFixed pub macros u mm safe).mono (by decide)
    intro z he
    subst z
    refine ⟨fun r h => (body.fixedEval_protected _ st (by decide) r h).trans (hr r h), ?_⟩
    simp (config := {decide := true}) [body, Code.block, Code.fixedEval, Code.evalNat,
      addressOp, r24,r43,r44,r45,r47,r53,r54,r55,r56, mem, image, insertBit]
  have hs : setup.fixedSafe w (readings pub) (.ofWords s m) := by
    change 0 < 2^w ∧ 1 < 2^w ∧ 2 < 2^w ∧ 3 < 2^w
    omega
  have init := (setup.runFixed pub macros s m hs).mono (show setup.slots ≤ 4 by decide) (Q := pre 0) (by
    intro z hz
    subst z
    refine ⟨fun r hr => setup.fixedEval_protected _ _ (by decide) r hr, ?_⟩
    simp (config := {decide := true}) [setup, Code.block, Code.fixedEval, Code.evalNat, image, NatState.ofWords])
  exact (init.seq fun u mm hu => run_counted_loop pub macros 53 46 body (2^n) 14 pre regs step 0
    (Nat.zero_le _) u mm hu).mono (by simp; omega) fun _ hz => ⟨hz.2.2.2.2.2,hz.1⟩

/-- The triple ordinal is exactly the ordinal used by the selected local-table
reader for the owned vertex. -/
theorem image_vertex {n d blocks : ℕ} (p : Packet n d blocks) (i : Fin (n+1)) (high : Bool)
    (j : Fin (2^n)) (base packet selector : ℕ) (before : ℕ → ℕ) :
    image base packet selector (2^i.val) (ownerBit i p.1.2 high).toNat before (2^n) (base+3*j.val+2) =
      (Tally.vertexOrder (n+1) (owned p i high j).val).val :=
  (image_at j.isLt base packet selector _ _ before).2.2.trans (number_owned p i high j).symm

end RoutingISA.OwnedVertex

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAOwnedVertexPrepare.lean
section

/-! # Computing the grouping bit and loop scales at a packet

The endpoint symbols and the orientation are supplied by the physical packet
decoder. A team compares its own grouping symbol to the upper endpoint, flips
the first coordinate on reversed packets, and builds both powers of two by
a scan of the fixed number of cube coordinates.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedVertex

open Cube Cube.Physical Cube.Physical.VertexIndex VPVNP.BurstRAM

/-- Group owner in 39, proposed grouping coordinate in 40, cube dimension
minus one in 48. The upper group and orientation come from packet registers
15 and 25. This initialization leaves the selector and packet base in place. -/
def shapeSetup : Code := .block [
  .constant 50 0, .constant 51 1, .constant 52 2, .copy 44 51, .copy 46 51,
  .ifEq 39 15 (.copy 45 51) (.copy 45 50),
  .ifEq 40 50 (.ifEq 25 51 (.binary .sub 45 51 45) .nop) .nop]

/-- Double the full half-cube count at each coordinate and the grouping place
only while below the declared grouping coordinate. -/
def shapeBody : Code := .block [
  .binary .mul 46 52 46, .ifLt 50 40 (.binary .mul 44 52 44) .nop, .binary .add 50 50 51]

/-- Prepare the inserted-bit arithmetic from the group and packet words. -/
def prepareShape : Code := .seq shapeSetup (.whileLt 50 48 shapeBody)

variable {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)

/-- The actual native computation of the owner bit, half-cube count, and
grouping place, with a fixed number of instructions per coordinate. -/
theorem prepareShape_run {n d blocks : ℕ} (p : Packet n d blocks) (i : Fin (n+1)) (high : Bool)
    (s : Bank w) (m : Memory w)
    (upper : (s 15).val = (p.1.1 i).val.2.val) (ori : (s 25).val = p.1.2.toNat)
    (group : (s 39).val = (groupSymbol p i high).val) (coord : (s 40).val = i.val)
    (dim : (s 48).val = n) (capacity : 2^n < 2^w) (two : 2 < 2^w) :
    BoundedRun pub macros prepareShape s m (shapeSetup.slots+n*(shapeBody.slots+1)+1) fun z =>
      z.reg 44 = 2^i.val ∧ z.reg 45 = (ownerBit i p.1.2 high).toNat ∧ z.reg 46 = 2^n ∧
      z.mem = readings m ∧ (∀ r : Reg, r.val < 44 → z.reg r = (s r).val) ∧ z.reg 47 = (s 47).val := by
  let inv (k : ℕ) (z : NatState) := z.reg 50 = k ∧ z.reg 48 = n ∧ z.reg 51 = 1 ∧ z.reg 52 = 2 ∧
    z.reg 44 = 2^(min k i.val) ∧ z.reg 45 = (ownerBit i p.1.2 high).toNat ∧ z.reg 46 = 2^k ∧
    z.mem = readings m ∧ (∀ r : Reg, r.val < 44 → z.reg r = (s r).val) ∧ z.reg 47 = (s 47).val
  have cond : ((s 39).val = (s 15).val) ↔ high = true := by
    rw [upper, group]
    cases high with
    | false => exact iff_of_false (Nat.ne_of_lt (p.1.1 i).property) (by decide)
    | true => simp [groupSymbol]
  have hi : i.val = 0 ↔ i = 0 := Fin.val_eq_zero_iff
  have init : BoundedRun pub macros shapeSetup s m shapeSetup.slots (inv 0) := by
    let st := NatState.ofWords s m
    have hw : w ≠ 0 := by rintro rfl; norm_num at two
    have safe : shapeSetup.fixedSafe w (readings pub) st := by
      cases high <;> cases hh : p.1.2 <;> by_cases h : i.val = 0 <;>
        simp (config := {decide := true}) [shapeSetup, Code.block, Code.fixedSafe, Code.fixedEval,
          Code.evalNat, Code.safeReadOnly, addressOpFits, st, NatState.ofWords, readings, cond, coord, ori, hh, h, hw, two]
    apply (shapeSetup.runFixed pub macros s m safe).mono le_rfl
    intro z he
    subst z
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      fun r hr => shapeSetup.fixedEval_protected _ _ (by decide) r hr, ?_⟩ <;>
      cases high <;> cases hh : p.1.2 <;> by_cases h : i.val = 0 <;>
      simp (config := {decide := true}) [shapeSetup, Code.block, Code.fixedEval, Code.evalNat, addressOp,
        dim, ownerBit, ← hi, hh, h, NatState.ofWords, readings, cond, coord, ori]
  have step (k : ℕ) (hk : k < n) (u : Bank w) (mm : Memory w) (hp : inv k (.ofWords u mm)) :
      BoundedRun pub macros shapeBody u mm shapeBody.slots (inv (k+1)) := by
    let st := NatState.ofWords u mm
    rcases hp with ⟨h50,h48,h51,h52,h44,h45,h46,hmem,hrest,h47⟩
    have h40 := (hrest 40 (by decide)).trans coord
    have fit : 2^(k+1) < 2^w := (Nat.pow_le_pow_right (by decide) hk).trans_lt capacity
    have inc : k+1 < 2^w := (show k+1 ≤ n from hk).trans_lt (Nat.lt_two_pow_self.trans capacity)
    have fd : 2 * 2^(min k i.val) < 2^w := by
      rw [← pow_succ']; exact (Nat.pow_le_pow_right (by decide) (by omega : min k i.val+1 ≤ k+1)).trans_lt fit
    rw [pow_succ'] at fit
    have safe : shapeBody.fixedSafe w (readings pub) st := by
      by_cases hl : k < i.val <;>
        simp (config := {decide := true}) [shapeBody, Code.block, Code.fixedSafe, Code.fixedEval,
          Code.evalNat, Code.safeReadOnly, addressOp, addressOpFits, st, h50,h51,h52,h40,h44,h46,hl,fit,fd,inc]
    apply (shapeBody.runFixed pub macros u mm safe).mono le_rfl
    intro z he
    subst z
    have hnext : 2^min (k+1) i.val = if k < i.val then 2*2^min k i.val else 2^min k i.val := by
      by_cases hl : k < i.val
      · simp [hl, Nat.min_eq_left hl.le, pow_succ']
      · simp [hl, Nat.min_eq_right (by omega : i.val ≤ k+1), Nat.min_eq_right (by omega : i.val ≤ k)]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      fun r hr => (shapeBody.fixedEval_protected _ st (by decide) r hr).trans (hrest r hr), ?_⟩ <;>
      by_cases hl : k < i.val <;>
      simp (config := {decide := true}) [shapeBody, Code.block, Code.fixedEval, Code.evalNat,
        addressOp, h50,h48,h51,h52,h40,h44,h45,h46,hmem,h47,hnext,hl,pow_succ']; omega
  exact (init.seq fun u mm hu => run_counted_loop pub macros 50 48 shapeBody n shapeBody.slots inv
    (fun _ _ hp => ⟨hp.1,hp.2.1⟩) step 0 (Nat.zero_le _) u mm hu).mono (by simp; omega)
    fun _ hp => by
      rcases hp with ⟨_,_,_,_,h44,h45,h46,mem,rest,h47⟩
      exact ⟨(by simpa [Nat.min_eq_right (by omega : i.val ≤ n)] using h44), h45,h46,mem,rest,h47⟩

end RoutingISA.OwnedVertex

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterLayout.lean
section

/-! # The scatter layout for an owned side of a physical cube packet

At each reserved endpoint the team guesses just the bits of its own demands.
A directed supply crossing the cut is copied from the shared group-pair list,
and a supply inside the group is guessed just once for both incident vertices.
Only positions below the selected edge width are used. The fixed table for a
selector, grouping coordinate and forced corner bit is independent of the input size.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open Tally VPVNP.BurstRAM VPVNP.MotifBase DiagonalResidueRAM

variable {n b h K s : ℕ}

/-- Addressed positions of the two rectangles following a packet selector. -/
abbrev BodySlot (n b h s : ℕ) := (Ends n × Fin (h*b)) ⊕ (Edge (n+1) × Fin (h*s))

/-- Width of the demand and supply rectangles. -/
def bodyWidth (n b h s : ℕ) := Fintype.card (Ends n)*(h*b)+Fintype.card (Edge (n+1))*(h*s)

/-- Consecutive rectangle addresses following the selector use the native edge and end orders. -/
def bodyOrder (n b h s : ℕ) : BodySlot n b h s ≃ Fin (bodyWidth n b h s) :=
  (Equiv.sumCongr (((endOrder n).prodCongr (Equiv.refl _)).trans finProdFinEquiv)
    (((edgeOrder (n+1)).prodCongr (Equiv.refl _)).trans finProdFinEquiv)).trans finSumFinEquiv

/-- An end's rectangular index agrees with the public bank offset. -/
theorem bodyOrder_end (e : Ends n) (j : Fin (h*b)) :
    selectorWidth n K h+(bodyOrder n b h s (.inl (e,j))).val = demandOffset n b h K e j := by
  change selectorWidth n K h+(j.val+(h*b)*(endOrder n e).val) = _+_*_+_
  ring

/-- A supply's reserved slot agrees with the table lookup's edge address. -/
theorem bodyOrder_supply (e : Edge (n+1)) (j : Fin (h*s)) :
    selectorWidth n K h+(bodyOrder n b h s (.inr (e,j))).val = supplyOffset n b h K s e j.val := by
  change selectorWidth n K h+(Fintype.card (Ends n)*(h*b)+(j.val+(h*s)*(edgeOrder (n+1) e).val)) = (_+_)+_*_+_
  ring

/-- The shared selector prefix uses the little-endian order expected by the lookup. -/
def selectorPositions (u : Selector n K h) : List Position :=
  List.ofFn fun j : Fin (selectorWidth n K h) => Position.selector
    (VPVNP.RAMSerialization.wordBits _ ⟨(selectorOrder n K h u).val,
      (selectorOrder n K h u).isLt.trans_le (Nat.le_pow_clog (by decide) _)⟩ j)

/-- Placement and input bit of a single position of the two rectangles. -/
def ownedPosition (u : Selector n K h) (i : Fin (n+1)) (bit : Bool)
    (x : Ends n → Fin (h*b) → Bool) (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool) :
    BodySlot n b h s → Position
  | .inl (e,j) =>
    if finTwoEquiv ((if e.2 then stop e.1 else start e.1) i) = bit
    then .localBit (x e j) else .unused
  | .inr (e,j) =>
    if hj : j.val < payload (onEdge s) u.2 e then
      if e.2 = i then .crossing (z e ⟨j.val,hj⟩)
      else if finTwoEquiv (e.1 i) = bit then .localBit (z e ⟨j.val,hj⟩) else .unused
    else .unused

/-- The expected routed or private source at every bank offset after the selector. -/
def bodyPositions (u : Selector n K h) (i : Fin (n+1)) (bit : Bool)
    (x : Ends n → Fin (h*b) → Bool) (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool) :
    List Position := List.ofFn fun j => ownedPosition u i bit x z ((bodyOrder n b h s).symm j)

/-- The fixed source modes depend on the decoded selector and chosen group only. -/
def bodyModes (b s : ℕ) (u : Selector n K h) (i : Fin (n+1)) (bit : Bool) : List Mode :=
  (bodyPositions (b := b) (s := s) u i bit (fun _ _ => false) (fun _ _ => false)).map
    (fun p => p.digit.mode)

/-- The mode table physically inserted in the instruction program applies to all assignments. -/
theorem bodyModes_eq (u : Selector n K h) (i : Fin (n+1)) (bit : Bool)
    (x : Ends n → Fin (h*b) → Bool) (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool) :
    (bodyPositions u i bit x z).map (fun p => p.digit.mode) = bodyModes b s u i bit := by
  simp only [bodyModes,bodyPositions,List.map_ofFn,Function.comp_def]
  congr 1
  funext j
  cases (bodyOrder n b h s).symm j with
  | inl q => rcases q with ⟨e,k⟩; simp only [ownedPosition]; split_ifs <;> rfl
  | inr q => rcases q with ⟨e,k⟩; simp only [ownedPosition]; split_ifs <;> rfl

/-- The scatter creates all and only the data required to look up an owned vertex. -/
theorem image_vertexAt {w : ℕ} (hw : 0 < w) (base : ℕ) (m : Memory w) (u : Selector n K h)
    (i : Fin (n+1)) (bit : Bool) (v : Vertex (n+1)) (hv : finTwoEquiv (v i) = bit)
    (x : Ends n → Fin (h*b) → Bool) (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool) :
    let sel := image (selectorPositions u) base m
    let out := image (bodyPositions u i bit x z) (base+selectorWidth n K h) sel
    VertexAt out base u v x z := by
  intro sel out
  have bitval (t : Bool) : (wordBit w t).val = t.toNat := by
    apply Nat.mod_eq_of_lt
    have h : 1 < 2^w := one_lt_pow₀ (by decide) hw.ne'
    exact t.toNat_le.trans_lt h
  have body {q : BodySlot n b h s} {t : Bool} (hq : (ownedPosition u i bit x z q).value = some t) :
      (out (base+selectorWidth n K h+(bodyOrder n b h s q).val)).val = t.toNat := by
    let j := bodyOrder n b h s q
    have len : (bodyPositions u i bit x z).length = bodyWidth n b h s := List.length_ofFn
    have h := image_at (bodyPositions u i bit x z) (base+selectorWidth n K h) sel
      ⟨j.val, by rw [len]; exact j.isLt⟩ (b := t) (by simpa [bodyPositions,j] using hq)
    exact (congrArg Fin.val h).trans (bitval _)
  constructor
  · intro j
    have len : (selectorPositions u).length = selectorWidth n K h := List.length_ofFn
    change (image _ _ sel _).val = _
    rw [image_outside _ _ _ (Or.inl (by have := j.isLt; omega))]
    have hj := image_at (selectorPositions u) base m ⟨j.val,by rw [len]; exact j.isLt⟩
      (b := VPVNP.RAMSerialization.wordBits _ ⟨(selectorOrder n K h u).val,
        (selectorOrder n K h u).isLt.trans_le (Nat.le_pow_clog (by decide) _)⟩ j)
      (by simp [selectorPositions,Position.value])
    exact (congrArg Fin.val hj).trans (bitval _)
  · intro e he j
    rw [← bodyOrder_end (s := s) e j, ← Nat.add_assoc]
    apply body
    simp [ownedPosition,he,hv,Position.value]
  · intro e he j
    let k : Fin (h*s) := ⟨j.val,j.isLt.trans_le (supplyWidth_le u e s)⟩
    rw [show j.val = k.val from rfl,← bodyOrder_supply (b := b) e k,← Nat.add_assoc]
    apply body
    simp only [ownedPosition,show k.val < payload (onEdge s) u.2 e from j.isLt,dite_eq_left]
    by_cases hi : e.2 = i
    · simp [hi,Position.value,k]
    · have localBit : finTwoEquiv (e.1 i) = bit := by
        obtain he | he := he
        · simpa [he] using hv
        · have eq : head e i = e.1 i := by simp [head, step, Pi.single_eq_of_ne (Ne.symm hi)]
          rw [← eq,he,hv]
      simp [hi,localBit,Position.value,k]

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterStreams.lean
section

/-! # The selector and crossing streams consumed by a physical packet

The per-packet crossing stream visits the directed edges in bank order and copies
exactly the selected prefix of every edge in the chosen direction. The length
is the packet's contribution to its broadcast row.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA VPVNP.BurstRAM VPVNP.MotifBase DiagonalResidueRAM Tally

/-- A bit in the routed selector prefix, if this is a selector position. -/
def Position.selectorBit : Position → Option Bool
  | .selector b => some b | _ => none

/-- A bit in the routed crossing suffix, if this position lies on the chosen cut. -/
def Position.crossBit : Position → Option Bool
  | .crossing b => some b | _ => none

/-- Values of the two routed input streams in memory. -/
def BitsAt {w : ℕ} (m : Memory w) (addr : ℕ) (bs : List Bool) : Prop :=
  ∀ j : Fin bs.length, m (addr+j.val) = wordBit w bs[j]

/-- The head of a routed word is the bit at its incoming cursor. -/
theorem BitsAt.head {w : ℕ} {m : Memory w} {addr : ℕ} {b : Bool} {bs : List Bool}
    (h : BitsAt m addr (b::bs)) : m addr = wordBit w b := by simpa using h 0

/-- Reading one routed word exposes the remaining stream at the next address. -/
theorem BitsAt.tail {w : ℕ} {m : Memory w} {addr : ℕ} {b : Bool} {bs : List Bool}
    (h : BitsAt m addr (b::bs)) : BitsAt m (addr+1) bs := by
  intro j
  simpa [Nat.add_assoc,Nat.add_comm 1] using h j.succ

/-- The physical cursor counters after this scatter. -/
theorem advance_counts (ps : List Position) (c : Cursor) :
    advance ps c = ⟨c.selector+(ps.filterMap Position.selectorBit).length,
      c.crossing+(ps.filterMap Position.crossBit).length,c.dest+ps.length⟩ := by
  induction ps generalizing c with
  | nil => simp [advance]
  | cons p ps ih =>
    rw [advance,ih]
    cases p <;> simp [List.filterMap_cons,Cursor.next,Position.selectorBit,Position.crossBit,Nat.add_assoc,Nat.add_comm 1]

/-- The two actual routed lists in their disjoint source region supply the hypotheses of the native image theorem. -/
theorem prepared_of_streams {w : ℕ} (src : Set ℕ) (ps : List Position) (c : Cursor) (m : Memory w)
    (sels : BitsAt m c.selector (ps.filterMap Position.selectorBit))
    (cross : BitsAt m c.crossing (ps.filterMap Position.crossBit))
    (selIn : ∀ j < (ps.filterMap Position.selectorBit).length, c.selector+j ∈ src ∧ c.selector+j < 2^w)
    (crossIn : ∀ j < (ps.filterMap Position.crossBit).length, c.crossing+j ∈ src ∧ c.crossing+j < 2^w)
    (destOut : ∀ j < ps.length, c.dest+j ∉ src ∧ c.dest+j < 2^w) : Prepared src ps c m := by
  induction ps generalizing c with
  | nil => trivial
  | cons p ps ih =>
    have dest := destOut 0 (by simp)
    simp only [Nat.add_zero] at dest
    have dest' (j : ℕ) (hj : j < ps.length) := destOut (j+1) (by simpa using hj)
    cases p with
    | selector b =>
      simp only [List.filterMap_cons,Position.selectorBit,Position.crossBit,List.length_cons] at sels cross selIn crossIn
      have hdr := selIn 0 (by omega)
      refine ⟨⟨dest.1,dest.2,by simpa using hdr.1,by simpa using hdr.2,sels.head⟩,?_⟩
      exact ih (c.next (.selector b)) sels.tail cross
        (fun j hj => by simpa [Cursor.next,Nat.add_assoc,Nat.add_comm 1] using selIn (j+1) (by omega))
        crossIn (fun j hj => by simpa [Cursor.next,Nat.add_assoc,Nat.add_comm 1] using dest' j hj)
    | crossing b =>
      simp only [List.filterMap_cons,Position.selectorBit,Position.crossBit,List.length_cons] at sels cross selIn crossIn
      have hdr := crossIn 0 (by omega)
      refine ⟨⟨dest.1,dest.2,by simpa using hdr.1,by simpa using hdr.2,cross.head⟩,?_⟩
      exact ih (c.next (.crossing b)) sels cross.tail selIn
        (fun j hj => by simpa [Cursor.next,Nat.add_assoc,Nat.add_comm 1] using crossIn (j+1) (by omega))
        (fun j hj => by simpa [Cursor.next,Nat.add_assoc,Nat.add_comm 1] using dest' j hj)
    | localBit b | unused =>
      refine ⟨⟨dest.1,dest.2,trivial⟩,?_⟩
      exact ih _ sels cross selIn crossIn (fun j hj => by simpa [Cursor.next,Nat.add_assoc,Nat.add_comm 1] using dest' j hj)

variable {n b h K s : ℕ}

private theorem filterMap_length {α β : Type*} (xs : List α) (f : α → Option β) :
    (xs.filterMap f).length = (xs.map fun x => (f x).isSome.toNat).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases hx : f x <;> simp [hx,ih, Nat.add_comm]

private theorem prefix_count {m k : ℕ} (hk : k ≤ m) :
    (∑ j : Fin m, (if j.val < k then 1 else 0 : ℕ)) = k := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < k then 1 else 0)]
  have cut : (Finset.range m).filter (· < k) = Finset.range k := by ext j; simp; omega
  rw [← Finset.sum_filter,cut]
  simp

/-- The number of copied crossing bits is independent of which of the two endpoint groups performs the scatter. -/
theorem body_cross_length (u : Selector n K h) (i : Fin (n+1)) (bit : Bool)
    (x : Ends n → Fin (h*b) → Bool) (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool) :
    ((bodyPositions u i bit x z).filterMap Position.crossBit).length =
      ∑ v : Vertex (n+1), payload (onEdge s) u.2 (v,i) := by
  classical
  rw [filterMap_length]
  simp only [bodyPositions,List.map_ofFn,List.sum_ofFn,Function.comp_def]
  rw [← Equiv.sum_comp (bodyOrder n b h s)]
  simp only [Equiv.symm_apply_apply,Fintype.sum_sum_type,Fintype.sum_prod_type]
  have hd (e : Ends n) (j : Fin (h*b)) :
      (Position.crossBit (ownedPosition u i bit x z (.inl (e,j)))).isSome.toNat = 0 := by
    simp only [ownedPosition]
    split_ifs <;> rfl
  have he (e : Edge (n+1)) (j : Fin (h*s)) :
      (Position.crossBit (ownedPosition u i bit x z (.inr (e,j)))).isSome.toNat =
        (if e.2 = i then (if j.val < payload (onEdge s) u.2 e then 1 else 0) else 0) := by
    simp only [ownedPosition]
    split_ifs <;> rfl
  simp only [hd,he,Finset.sum_const_zero,zero_add]
  simp [Finset.sum_ite_irrel,prefix_count (supplyWidth_le u _ s)]

/-- An owned physical packet consumes precisely its contribution to the verified declaration row. -/
theorem body_crossCount {d blocks : ℕ} (select : Packet n d blocks → Selector n K h)
    (p : Packet n d blocks) (i : Fin (n+1)) (bit : Bool)
    (x : Ends n → Fin (h*b) → Bool) (z : (e : Edge (n+1)) → Fin (payload (onEdge s) (select p).2 e) → Bool) :
    ((bodyPositions (select p) i bit x z).filterMap Position.crossBit).length =
      Physical.crossCount b s select (.inl p) i := body_cross_length ..

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterPaddingStage.lean
section

/-! # Loading the endpoint owner and the directed-bin padding interval

The lookup decodes the source or target digit of the ordered-pair index. The cache
then loads the width and three consecutive metadata words and uses the occupied
width as the first padding ordinal.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM HostScatter

/-- Select the label of this end and look up the group owner for the native axis. -/
def ownerStep (side : Bool) : Code := .block [
  .binary (if side then .mod else .div) 33 13 7, .binary .div 33 33 6,
  .binary .mod 33 33 4, .binary .add 33 8 33, .load 33 33]

/-- Fill the native bit-checker registers with the unused suffix of one bin. -/
def cacheStep (side : Bool) : Code := .block [
  .binary .add 34 9 13, .load 17 34, .binary .mul 15 25 26, .binary .sub 15 15 17, .copy 16 13,
  .binary .mul 34 3 13, .binary .add 34 11 34, .load 18 34, .binary .add 34 34 1, .load 19 34,
  .binary .add 34 34 1, .load 20 34, .copy 21 (if side then 1 else 0), .copy 22 0]

/-- Actual owner lookup from the chosen axis digit, preserving the public cache, directory
index and all memory words. -/
theorem run_ownerStep {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (l : Layout) {key : ℕ} (hk : key < l.count) (side : Bool) (s : Bank w) (m : Memory w)
    (fit : l.Fits w (readings m)) (ready : l.Ready (.ofWords s m)) (idx : (s 13).val = key) :
    BoundedRun pub mac (ownerStep side) s m (ownerStep side).slots
      (fun z => l.Ready z ∧ z.reg 13 = key ∧ z.reg 33 = l.owner (readings m) key side ∧ z.mem = readings m) := by
  let z := NatState.ofWords s m
  change l.Ready z at ready
  change z.reg 13 = key at idx
  obtain ⟨r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r11,r12,r24,r25,r26,r27,r28,r29⟩ := ready
  have ha := fit.owner key hk side
  have safe : (ownerStep side).fixedSafe w (readings pub) z := by
    cases side <;> simpa (config := {decide := true})
      [ownerStep,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,
        addressOpFits,addressOp,idx,r4,r6,r7,r8,fit.groups,fit.labels,fit.place,Layout.ownerAt,Layout.label] using ha
  apply ((ownerStep side).runFixed pub mac s m safe).mono le_rfl
  rintro _ rfl
  change l.Ready ((ownerStep side).fixedEval (readings pub) z) ∧ _
  cases side <;> simp (config := {decide := true})
    [ownerStep,Code.block,Code.fixedEval,Code.evalNat,addressOp,Layout.Ready,Layout.owner,Layout.ownerAt,
      Layout.label,r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r11,r12,r24,r25,r26,r27,r28,r29,idx,z] <;> simp [NatState.ofWords]

set_option maxHeartbeats 1200000 in
/-- Actual register contents for the entire directed-bin suffix. Its width is the
bin capacity minus the occupied width read from the live width array. -/
theorem run_cacheStep {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (l : Layout) {key : ℕ} (hk : key < l.count) (side : Bool) (s : Bank w) (m : Memory w)
    (fit : l.Fits w (readings m)) (ready : l.Ready (.ofWords s m)) (idx : (s 13).val = key) :
    BoundedRun pub mac (cacheStep side) s m (cacheStep side).slots
      (fun z => l.Ready z ∧ z.reg 13 = key ∧ (l.fields (readings m) key side).Ready z ∧ z.mem = readings m) := by
  let z := NatState.ofWords s m
  change l.Ready z at ready
  change z.reg 13 = key at idx
  obtain ⟨r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r11,r12,r24,r25,r26,r27,r28,r29⟩ := ready
  have triple := fit.tripleAddress key hk
  have used : z.mem (l.widths+key) ≤ l.blocks*l.bc := fit.used key hk
  have stride : l.blocks*l.bc < 2^w := fit.stride
  have safe : (cacheStep side).fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [cacheStep,Code.block,Code.fixedSafe,Code.fixedEval,
      Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,idx,r1,r3,r9,r11,r25,r26,
      fit.widthAddress key hk,stride,used]
    omega
  apply ((cacheStep side).runFixed pub mac s m safe).mono le_rfl
  rintro _ rfl
  change l.Ready ((cacheStep side).fixedEval (readings pub) z) ∧ _
  cases side <;> simp (config := {decide := true})
    [cacheStep,Code.block,Code.fixedEval,Code.evalNat,addressOp,Layout.Ready,Layout.fields,Layout.stride,
      BitFields.Ready,BitFields.read,r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r11,r12,r24,r25,r26,r27,r28,r29,
      idx,z] <;> simp [NatState.ofWords]

end Cube.Padding

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISARowAccumPhysical.lean
section

/-! # Native row totals for the actual selected packet and singleton

A packet decodes its selector into scratch words and tallies their directions.
The row postcondition gives the genuine physical crossing count, while the
decoded edge ordinals remain available for subsequent local vertex processing.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.RowAccum

open RoutingISA VPVNP.BurstRAM Physical Tally

/-- Decode the whole physical selector, then accumulate the actual local crossing widths. -/
def packetFromSelector : RoutingISA.Code := .seq decodeLoop packetLoop

/-- A packet contributes its precise physical counts to the contiguous array and
leaves the canonical edge ordinals in scratch. All other memory words are preserved. -/
theorem packetFromSelector_run {w n d blocks K h : ℕ} (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (r : Bank w) (m : Memory w) (base src b s : ℕ)
    (select : Packet n d blocks → Selector n K h) (p : Packet n d blocks)
    (rsel : (r 43).val = (selectorOrder n K h (select p)).val)
    (radix : (r 44).val = Fintype.card (Edge (n+1)))
    (rb : (r 45).val = base) (rd : (r 46).val = n+1) (rs : (r 47).val = src)
    (rh : (r 48).val = h) (rwth : (r 49).val = s)
    (room : base+(n+1) ≤ 2^w) (scratch : src+h ≤ 2^w)
    (separate : src+h ≤ base ∨ base+(n+1) ≤ src)
    (fit : ∀ j < n+1, readings m (base+j) + h*s < 2^w) :
    BoundedRun pub macros packetFromSelector r m (15*h+7) (fun z =>
      (∀ j : Fin (n+1), z.mem (base+j) = readings m (base+j) + crossCount b s select (.inl p) j) ∧
      (∀ i : Fin h, z.mem (src+i) = (edgeOrder (n+1) ((select p).2 i)).val) ∧
      ∀ a, (a < base ∨ base+(n+1) ≤ a) → (a < src ∨ src+h ≤ a) → z.mem a = readings m a) := by
  let u := select p
  let E := Fintype.card (Edge (n+1))
  let raw := (selectorOrder n K h u).val
  have decode := decodeLoop_run pub macros r m src E h raw rsel radix rs rh Fintype.card_pos scratch
  rw [show 15*h+7 = (6*h+4)+(9*h+3) by omega]
  apply decode.seq
  intro t mt hd
  obtain ⟨hmem,keep⟩ := hd
  change readings mt = digitImage (readings m) src E raw h at hmem
  have decoded (k : Fin h) : readings mt (src+k) = (edgeOrder (n+1) (u.2 k)).val := by
    rw [hmem,digitImage,ite_eq_left (by have := k.isLt; omega),Nat.add_sub_cancel_left]
    exact selectorOrder_digit u k
  have untouched (a : ℕ) (ha : a < src ∨ src+h ≤ a) : readings mt a = readings m a := by
    rw [hmem,digitImage,ite_eq_right (by omega)]
  have rowOld (j : ℕ) (hj : j < n+1) : readings mt (base+j) = readings m (base+j) :=
    untouched _ (by omega)
  let dir k := (mt (src+k)).val % (n+1)
  have count := packetLoop_run pub macros t mt base (n+1) src h s
    ((keep 45 (by decide)).trans rb) ((keep 46 (by decide)).trans rd)
    ((keep 47 (by decide)).trans rs) ((keep 48 (by decide)).trans rh)
    ((keep 49 (by decide)).trans rwth) (Nat.succ_pos n) room scratch separate
    (fun j hj => (rowOld j hj).symm ▸ fit j hj)
  apply count.mono le_rfl
  intro z hz
  change z.mem = packetImage (readings mt) base s dir h at hz
  have directions (i : Fin h) : dir i = ((select p).2 i).2.val := by
    change readings mt (src+i) % (n+1) = _
    rw [decoded,edgeOrder_mod]
  have outside (a : ℕ) (ha : a < base ∨ base+(n+1) ≤ a) : z.mem a = readings mt a := by
    have no (k : ℕ) : a ≠ base+dir k := by have : dir k < n+1 := Nat.mod_lt _ (Nat.succ_pos n); omega
    simp [hz,packetImage,no]
  refine ⟨fun j => ?_, fun i => (outside (src+i) (by have := i.isLt; omega)).trans (decoded i),
    fun a ha hb => (outside a ha).trans (untouched a hb)⟩
  rw [hz,packetImage_crossCount b s base select p _ _ directions,rowOld _ j.isLt]

/-- The row update for a physical singleton reads its original ordered endpoints
and preserves the complement of the row array, including other singleton slots. -/
theorem singlePhysical_run {w n d blocks K h : ℕ} (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (r : Bank w) (m : Memory w) (base b s : ℕ)
    (select : Packet n d blocks → Selector n K h) (slot : SingleSlot n d blocks (h*b))
    (rb : (r 45).val = base) (rdim : (r 46).val = n+1) (rd : (r 47).val = d)
    (rx : (r 24).val = (finFunctionFinEquiv slot.1.val.1).val)
    (ry : (r 25).val = (finFunctionFinEquiv slot.1.val.2).val)
    (room : base+(n+1) ≤ 2^w)
    (fit : ∀ j : Fin (n+1), readings m (base+j) + crossCount b s select (.inr slot) j < 2^w) :
    BoundedRun pub macros singleLoop r m (13*(n+1)+5) (fun z =>
      (∀ j : Fin (n+1), z.mem (base+j) = readings m (base+j) + crossCount b s select (.inr slot) j) ∧
      ∀ a, a < base ∨ base+(n+1) ≤ a → z.mem a = readings m a) := by
  have pos : 0 < d := Nat.zero_lt_of_lt (slot.1.val.1 0).isLt
  have safe (j : ℕ) (hj : j < n+1) :
      readings m (base+j) + unequalDigit d (finFunctionFinEquiv slot.1.val.1)
        (finFunctionFinEquiv slot.1.val.2) j < 2^w := by
    have he := unequalDigit_crossCount b s select slot (⟨j,hj⟩ : Fin (n+1))
    rw [show j = (⟨j,hj⟩ : Fin (n+1)).val from rfl,he]
    exact fit ⟨j,hj⟩
  apply (singleLoop_run pub macros r m base (n+1) d _ _ rb rdim rd rx ry pos room safe).mono le_rfl
  intro z hz
  refine ⟨fun j => ?_,fun a ha => ?_⟩
  · rw [hz,singleImage_crossCount]
  · rw [hz,singleImage,ite_eq_right (by omega),Nat.add_zero]

end Cube.RowAccum

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISARowAccumSubtotals.lean
section

/-! # The local mixed-radix tallies equal the physical declaration row

A strict row runs the packet counter and both singleton orientations.
A diagonal row has only one singleton orientation. The sums below are over
exactly the accepted positions of those counters and their physical bit slots.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.RowAccum

open Physical Owned
open scoped Classical BigOperators

variable {n d blocks h K : ℕ}

private theorem fiberSum {X : Type*} [Fintype X] (P : X → Prop) [DecidablePred P] (f : X → ℕ) :
    (∑ x : {x // P x}, f x.val) = ∑ x : X, if P x then f x else 0 := by
  exact (Finset.sum_subtype (Finset.univ.filter P) (fun _ => by simp) f).symm.trans (Finset.sum_filter ..)

private theorem rowSum {width : ℕ} (i j : Fin (n+1)) (r : Sym2 (Fin d))
    (f : Item n d blocks width → Fin (n+1) → ℕ) :
    (∑ p : {p : Packet n d blocks // itemRow i (.inl p : Item n d blocks width) = r}, f (.inl p.val) j) +
    (∑ z : {z : SingleSlot n d blocks width // itemRow i (.inr z : Item n d blocks width) = r},
      f (.inr z.val) j) = subtotals itemRow f i r j := by
  rw [fiberSum (fun p : Packet n d blocks => itemRow i (.inl p : Item n d blocks width) = r)
    (fun p => f (.inl p) j), fiberSum (fun z : SingleSlot n d blocks width =>
      itemRow i (.inr z : Item n d blocks width) = r) (fun z => f (.inr z) j),
    subtotals, Fintype.sum_sum_type]

/-- For unequal row symbols the packet slots and the two disjoint singleton scans
give the actual declared count at every candidate coordinate. -/
theorem strictRow_subtotal (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i j : Fin (n+1)) (sym : Symbols d) :
    (∑ t : {t : Fin (packetTrials n d blocks) // packetTrialValid t},
        crossCount b s select (.inl (packetRowEquiv i sym t).val) j) +
    (∑ k : SingleScan blocks (h*b) i sym.val.1 sym.val.2 ⊕ SingleScan blocks (h*b) i sym.val.2 sym.val.1,
        crossCount b s select (.inr (singleStrictRowEquiv blocks (h*b) i _ _ sym.property.ne k).val) j) =
      subtotals itemRow (crossCount b s select) i (Sym2.mk sym.val.1 sym.val.2) j := by
  let e := (packetRowEquiv (blocks := blocks) i sym).trans
    (Equiv.subtypeEquivRight fun p => (packet_itemRow_eq_iff (width := h*b) i sym p).symm)
  let g := singleStrictRowEquiv blocks (h*b) i sym.val.1 sym.val.2 sym.property.ne
  exact (congrArg₂ (· + ·)
    (Equiv.sum_comp e (fun p => crossCount b s select (.inl p.val) j))
    (Equiv.sum_comp g (fun z => crossCount b s select (.inr z.val) j))).trans (rowSum ..)

/-- For a diagonal row there are no packet contributions and one ordered singleton
scan gives the entire row. In particular the selected cut itself has zero width. -/
theorem diagonalRow_subtotal (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i j : Fin (n+1)) (a : Fin d) :
    (∑ k : SingleScan blocks (h*b) i a a,
        crossCount b s select (.inr (singleDiagRowEquiv blocks (h*b) i a k).val) j) =
      subtotals itemRow (crossCount b s select) i (Sym2.mk a a) j := by
  let g := singleDiagRowEquiv blocks (h*b) i a
  rw [Equiv.sum_comp g (fun z => crossCount b s select (.inr z.val) j)]
  have empty (p : Packet n d blocks) : itemRow i (.inl p : Item n d blocks (h*b)) ≠ Sym2.mk a a :=
    fun eq => packet_row_not_diag i p (eq ▸ Sym2.mk_isDiag_iff.mpr rfl)
  rw [← rowSum i j (Sym2.mk a a) (crossCount b s select),
    fiberSum (fun p : Packet n d blocks => itemRow i (.inl p : Item n d blocks (h*b)) = Sym2.mk a a)
      (fun p => crossCount b s select (.inl p) j)]
  simp [empty]

end Cube.RowAccum

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterPaddingSetup.lean
section

/-! # Loading the padding verifier from the genuine RAM frame and powers table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open private indirect_eval from OAI.Computability.BorderVNP.CubeSharedRowsEmission

/-- Load all fixed bases, the exponent at the selected axis, and the number of
ordered label pairs. The caller supplies only the original shared frame address. -/
def setup : Code := .block [
  .constant 0 0, .constant 1 1, .constant 2 2, .constant 3 3,
  readFrame 4 62 63 59, readFrame 7 62 63 56, .binary .mul 5 7 7,
  readFrame 8 62 63 77, readFrame 9 62 63 57, readFrame 11 62 63 91,
  readFrame 12 62 63 88, readFrame 6 62 63 62, readFrame 27 62 63 63,
  SharedRows.indirect 34 5, .binary .add 6 6 34, .load 6 6,
  SharedRows.indirect 24 8, SharedRows.indirect 25 7,
  readFrame 26 62 63 61, readFrame 27 62 63 93, readFrame 28 62 63 94, readFrame 29 62 63 0]

/-- Actual frame, declaration and selected powers-table addresses are representable. -/
structure HeaderFits (w frame : ℕ) (mem : ℕ → ℕ) : Prop where
  frameEnd : frame+94 < 2^w
  declarationEnd : mem (frame+63)+8 < 2^w
  selectedPower : mem (frame+62)+mem (mem (frame+63)+5) < 2^w
  pairs : mem (frame+56)*mem (frame+56) < 2^w

set_option maxHeartbeats 800000 in
/-- The genuine startup instructions populate the register cache from the supplied
memory image, leaving all its words intact. -/
theorem run_setup {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (frame : ℕ) (atFrame : readings pub 0=frame)
    (room : HeaderFits w frame (readings m)) :
    BoundedRun pub macros setup s m setup.slots (fun z =>
      (Layout.fromFrame frame (readings m)).Ready z ∧ z.mem=readings m) := by
  obtain ⟨endFrame,header,power,pairs⟩ := room
  have fs (d : Reg) (f : Word 8) (z : NatState) (h : f.val ≤ 94) :
      (readFrame d 62 63 f).fixedSafe w (readings pub) z :=
    readFrame_fixedSafe d f _ z w (by rw [atFrame]; omega)
  have hw : w ≠ 0 := by rintro rfl; norm_num at endFrame
  have safe : setup.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [setup,Code.block,Code.fixedSafe,Code.safeReadOnly,Code.fixedEval,
      Code.evalNat,readFrame_fixedEval,SharedRows.indirect,NatState.ofWords,atFrame,addressOpFits,addressOp,hw,fs]
    omega
  apply (setup.runFixed pub macros s m safe).mono le_rfl
  rintro _ rfl
  simp (config := {decide := true}) [Layout.Ready,Layout.fromFrame,Layout.count,setup,Code.block,Code.fixedEval,
    Code.evalNat,readFrame_fixedEval,indirect_eval,NatState.ofWords,atFrame,addressOp]

end Cube.Padding

end BorderVNP
end Computability
end OAI

end
