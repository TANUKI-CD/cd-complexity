-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.CellPrivateTranslateScale
import OAI.Computability.BorderVNP.CellTypedRecordSize
import OAI.Computability.BorderVNP.CellCQFListMapCost
import OAI.Computability.BorderVNP.PackedBankProfileRowSize
import OAI.Computability.BorderVNP.CellProfileEmitRows

-- OAI/Computability/BorderVNP/CellRecordEmitCost.lean
section

/-! # Actual native cost of constructing every public wiring descriptor

The native compiler counts stored boxes once. Its common mapping environment
is this one scalar, so the possibly high-degree profile procedure only sees
one fixed-dictionary record with binary addresses. The degree in the length
of the complete directory is at most ten.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

/-- The emitted leaf's input consists of one count followed by one actual record. -/
def RowInputs (D : Directory) (H : ℕ) : Prop :=
  ∀ r ∈ D.records, (prodCode Nat.bits Typed.record (D.boxes.length,r)).length ≤ H

/-- A raw per-record field count and the maximum binary integer width control
the small words submitted to the isolated compiler. -/
theorem rowInputs_of_fields (D : Directory) (p : ℕ) {U B : ℕ} (h : RawFields D p U)
    (hrows : ∀ r ∈ D.records, (Packet.record r).length ≤ B) :
    RowInputs D ((64*B+3)*(U.size+1)) := by
  intro r hr
  have := typed_record_length_of_field_count D p h hrows r hr
  have := Nat.size_le_size h.lengths.1
  simp only [prodCode,pairBits_length,Nat.size_eq_bits_len]
  rw [Nat.add_mul]
  omega

/-- The pointwise clock uses the input length for one record separately from
the encoded size of the complete directory. -/
noncomputable def recordScale (D : Directory) (H : ℕ) :=
  (Typed.directory D).length + H + smallGuard.bound.eval H + 4

private theorem directory_lengths (D : Directory) :
    (boxesCode D.boxes).length + (recordsCode D.records).length ≤ (Typed.directory D).length := by
  simp only [Typed.directory,prodCode,pairBits_length,boxesCode,recordsCode]
  omega

private theorem map_envelope (X : ℕ) (hx : 1 ≤ X) :
    X*(X+(4*X)^9+(6*X^2)^2+1) ≤ 300000*X^10 := by
  have h2 := Nat.pow_le_pow_right (show 0<X by omega) (show 2 ≤ 10 by decide)
  have h5 := Nat.pow_le_pow_right (show 0<X by omega) (show 5 ≤ 10 by decide)
  have h1 := Nat.pow_le_pow_right (show 0<X by omega) (show 1 ≤ 10 by decide)
  nlinarith only [h2,h5,h1,Nat.zero_le (X^10)]

/-- Actual runtime of the complete fixed public-record serializer at its real directory
and bounded per-record inputs, with a degree-ten dependence on total metadata length. -/
theorem getRecordGuards_cost : ∃ K : ℕ, ∀ D H, RowInputs D H →
    getRecordGuards.cost D ≤ K*(recordScale D H)^10 := by
  let mapper := Procedure.listMapWith (f := fun n r => CellMacro.Generator.serialized 8 (countedGuard n r))
    (.box 0 0 0 0) [] smallGuard
  let gather := getBoxCount.pair getRecords
  let J := Procedure.listJoinWords.bound.eval 1
  let G := gather.bound.eval 1
  obtain ⟨K,hK⟩ := Procedure.cost_listMapWith Nat.bits Typed.record id (.box 0 0 0 0) []
  refine ⟨300000*K+16*J+G+40, fun D H hrow => ?_⟩
  let X := recordScale D H
  let C := smallGuard.bound.eval H
  let L := H+C
  let data := (D.boxes.length,D.records)
  let frames := D.records.map fun r => CellMacro.Generator.serialized 8 (countedGuard D.boxes.length r)
  have hsize : (Typed.directory D).length + L + 4 = X := by simp [L,C,X,recordScale,Nat.add_assoc]
  have hx : 1 ≤ X := by omega
  have hd := directory_lengths D
  have hbl := list_length_le_code (listCode Typed.factor) D.boxes
  have hrl := list_length_le_code Typed.record D.records
  have hbits : D.boxes.length.bits.length ≤ D.boxes.length := by rw [Nat.size_eq_bits_len]; exact Nat.size_le.mpr Nat.lt_two_pow_self
  change D.boxes.length ≤ (boxesCode D.boxes).length at hbl
  change D.records.length ≤ (recordsCode D.records).length at hrl
  have hdlen : (prodCode Nat.bits (listCode Typed.record) data).length+1 ≤ 4*X := by
    simp only [data,prodCode,pairBits_length]
    change 2*D.boxes.length.bits.length+(recordsCode D.records).length+1+1 ≤ _
    omega
  have hrows : D.records.length+1 ≤ X := by omega
  have hout (r : Record) (hr : r ∈ D.records) :
      (CellMacro.Generator.serialized 8 (countedGuard D.boxes.length r)).length ≤ L := by
    apply (smallGuard.output_length_le (D.boxes.length,r)).trans
    exact Nat.add_le_add (hrow _ hr) (Procedure.eval_nat_mono _ (hrow _ hr))
  have hcost (r : Record) (hr : r ∈ D.records) : smallGuard.cost (D.boxes.length,r) ≤ C :=
    (smallGuard.cost_le_bound _).trans (Procedure.eval_nat_mono _ (hrow _ hr))
  have hs : Procedure.tabSpan (prodCode Nat.bits (listCode Typed.record)) D.records.length data L ≤ 6*X^2 := by
    unfold Procedure.tabSpan
    have hh : (D.records.length+1)*(L+1) ≤ X*X := Nat.mul_le_mul hrows (by omega)
    have hp : X ≤ X^2 := Nat.le_self_pow (by decide) _
    rw [pow_two] at hp ⊢
    omega
  have hm := hK (f := fun n r => CellMacro.Generator.serialized 8 (countedGuard n r)) smallGuard data (L := L) (C := C) hout hcost
  change mapper.cost data ≤ K*(D.records.length+1)*(C+_+_+1) at hm
  have hm' : mapper.cost data ≤ (300000*K)*X^10 := by
    apply hm.trans
    calc _ ≤ K*X*(X+(4*X)^9+(6*X^2)^2+1) := by gcongr; dsimp [L] at hsize; omega
         _ = K*(X*(X+(4*X)^9+(6*X^2)^2+1)) := Nat.mul_assoc ..
         _ ≤ K*(300000*X^10) := Nat.mul_le_mul_left _ (map_envelope X hx)
         _ = _ := by ring
  have hf := listCode_length_map_bound id (fun r => CellMacro.Generator.serialized 8 (countedGuard D.boxes.length r))
    D.records L hout
  change (listCode id frames).length ≤ D.records.length*(2*L+2)+1 at hf
  have hf' : (listCode id frames).length+1 ≤ 4*X^2 := by
    have hh := Nat.mul_le_mul (show D.records.length ≤ X by omega) (show 2*L+2 ≤ 2*X by omega)
    rw [Nat.mul_left_comm X 2 X,← pow_two] at hh
    have hp := Nat.one_le_pow 2 X hx
    omega
  have hpow (k : ℕ) (hk : k ≤ 10) : X^k ≤ X^10 := Nat.pow_le_pow_right (by omega) hk
  have hj : Procedure.listJoinWords.cost frames ≤ (16*J)*X^10 := by
    apply (Procedure.cost_listJoinWords frames).trans
    calc _ ≤ J*(4*X^2)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hf' 2)
         _ = (16*J)*X^4 := by ring
         _ ≤ _ := Nat.mul_le_mul_left _ (hpow _ (by decide))
  have hg := gather.cost_pow D (d := 4) (by dsimp [gather]; cqf_degree)
  have hg' := hg.trans (Nat.mul_le_mul_left G ((Nat.pow_le_pow_left (show (Typed.directory D).length+1 ≤ X by omega) 4).trans (hpow _ (by decide))))
  have hh := Procedure.cost_comp mapper gather D
  change (mapper.comp gather).cost D ≤ mapper.cost data + (4*(prodCode Nat.bits (listCode Typed.record) data).length+2) + gather.cost D at hh
  have hj' := Procedure.cost_comp Procedure.listJoinWords (mapper.comp gather) D
  change (Procedure.listJoinWords.comp (mapper.comp gather)).cost D ≤ Procedure.listJoinWords.cost frames + (4*(listCode id frames).length+2) + (mapper.comp gather).cost D at hj'
  unfold getRecordGuards
  rw [Procedure.cost_congrFun]
  change (Procedure.listJoinWords.comp (mapper.comp gather)).cost D ≤ (300000*K+16*J+G+40)*X^10
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul]
  have hp₁ : X ≤ X^10 := by simpa using hpow 1 (by decide)
  have hp₂ := hpow 2 (by decide)
  omega

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellRecordEmitPhysicalCost.lean
section

/-! # Public-record construction on the physical private clock

The complete directory can grow quadratically in the cell's load. A single
profile record is polylogarithmic for the fixed paid crossing dictionary.
Only that smaller word reaches the profile serializer. Consequently the
exponent in the load is twenty, independent of the profile leaf's clock.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

/-- An arbitrary binary width scale can be used for the bounded metadata fields;
the exponent in the physical cell size is the fixed value twenty. -/
theorem getRecordGuards_meter_physical (B j : ℕ) : ∃ K k : ℕ, ∀ (D : Directory) (M E L : ℕ),
    1 ≤ L → (Typed.directory D).length ≤ B*(M+E+1)^2*L^j → RowInputs D (B*L^j) →
    getRecordGuards.meter D ≤ K*(M+E+1)^20*L^k := by
  obtain ⟨C,hC⟩ := getRecordGuards_cost
  let d := smallGuard.bound.natDegree
  let a := smallGuard.bound.eval 1*(B+1)^d
  let c := 2*B+a+4
  let e := j*(d+1)
  refine ⟨2*C*c^10+2*B+1,e*10,?_⟩
  intro D M E L hL hd hr
  let N := M+E+1
  let Z := N^2*L^e
  have hN : 1 ≤ N := by dsimp [N]; omega
  have hp : 1 ≤ Z := Nat.mul_pos (Nat.one_le_pow _ _ hN) (Nat.one_le_pow _ _ hL)
  have hj : j ≤ e := Nat.le_mul_of_pos_right _ (by omega)
  have hjd : j*d ≤ e := by dsimp [e]; rw [Nat.mul_succ]; omega
  have hpow (k : ℕ) (hk : k ≤ e) : L^k ≤ Z := (Nat.pow_le_pow_right (by omega) hk).trans
    (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ hN))
  have hplus : B*L^j+1 ≤ (B+1)*L^j := by
    rw [Nat.succ_mul]
    have := Nat.one_le_pow j L hL
    omega
  have heval : smallGuard.bound.eval (B*L^j) ≤ a*Z := by
    apply (Procedure.clock_eval_pow ..).trans
    calc _ ≤ smallGuard.bound.eval 1*((B+1)*L^j)^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hplus _)
         _ = a*L^(j*d) := by rw [Nat.mul_pow,← Nat.pow_mul,Nat.mul_assoc]
         _ ≤ _ := Nat.mul_le_mul_left _ (hpow _ hjd)
  have hdata : (Typed.directory D).length ≤ B*Z :=
    hd.trans (by dsimp [Z,N]; rw [Nat.mul_assoc]; gcongr)
  have hscale : recordScale D (B*L^j) ≤ c*Z := by
    have h₁ := Nat.mul_le_mul_left B (hpow _ hj)
    dsimp [recordScale,c]
    nlinarith only [hdata,heval,h₁,hp]
  have hZ : Z^10 = N^20*L^(e*10) := by
    rw [show Z = N^2*L^e from rfl,Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul]
  have h₁ := (hC D (B*L^j) hr).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hscale 10))
  rw [Nat.mul_pow,hZ,← Nat.mul_assoc] at h₁
  have hdom : Z ≤ N^20*L^(e*10) := by
    rw [← hZ]
    exact Nat.le_self_pow (by decide) _
  have hdata' := hdata.trans (Nat.mul_le_mul_left B hdom)
  have h1 : 1 ≤ N^20*L^(e*10) := hp.trans hdom
  have ho := getRecordGuards.output_length_le_cost D
  unfold Procedure.meter
  change _ ≤ (2*C*c^10+2*B+1)*N^20*L^(e*10)
  rw [Nat.mul_assoc (2*C*c^10+2*B+1),Nat.add_mul,Nat.add_mul,Nat.one_mul]
  rw [Nat.mul_assoc 2 C (c^10),Nat.mul_assoc 2 (C*c^10),Nat.mul_assoc 2 B]
  dsimp only [id_eq] at ho ⊢
  omega

/-- The stored one-copy mass, numerical field bounds, and fixed field count of each
physical record suffice for the clock of the native serializer. -/
theorem getRecordGuards_meter_of_fields (A B j R : ℕ) : ∃ K k : ℕ, ∀ (D : Directory) (p M E U n : ℕ),
    D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D p U → U ≤ B*(n+2)^j →
    (∀ r ∈ D.records, (Packet.record r).length ≤ R) →
    getRecordGuards.meter D ≤ K*(M+E+1)^20*(n.size+1)^k := by
  let c₁ := 300*(8*A+4)*(B.size+j+1)
  let c₂ := (64*R+3)*(B.size+j+1)
  let c := max c₁ c₂
  obtain ⟨K,k,h⟩ := getRecordGuards_meter_physical c 1
  refine ⟨K,k,fun D p M E U n hs hstore hr hu hrows => h D M E (n.size+1) (by omega) ?_ ?_⟩
  · rw [pow_one]
    have ht := typed_directory_length_static D p hs hstore hr hu
    change (Typed.directory D).length ≤ c₁*(M+1)^2*(n.size+1) at ht
    exact ht.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (le_max_left ..)
      (Nat.pow_le_pow_left (by omega) 2)))
  · rw [pow_one]
    intro r hx
    apply (rowInputs_of_fields D p hr hrows r hx).trans
    have hw := CellMacro.Generator.size_of_polynomial_field hu
    have hw' : U.size+1 ≤ (B.size+j+1)*(n.size+1) := by
      rw [Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.mul_succ B.size]
      omega
    calc
      _ ≤ (64*R+3)*((B.size+j+1)*(n.size+1)) := Nat.mul_le_mul_left _ hw'
      _ = c₂*(n.size+1) := (Nat.mul_assoc ..).symm
      _ ≤ c*(n.size+1) := Nat.mul_le_mul_right _ (le_max_right ..)

/-- The public pass also works with a binary width bound directly, allowing
record addresses to depend on both the base input and the stretching factor. -/
theorem getRecordGuards_meter_of_width (A B j R : ℕ) :
    ∃ K k : ℕ, 0 < K ∧ 0 < k ∧ ∀ (D : Directory) (p M E U L : ℕ),
      D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D p U →
      1 ≤ L → U.size+1 ≤ B*L^j → (∀ r ∈ D.records, (Packet.record r).length ≤ R) →
      getRecordGuards.meter D ≤ K*(M+E+1)^20*L^k := by
  let c₁ := 300*(8*A+4)*B
  let c₂ := (64*R+3)*B
  let c := max c₁ c₂
  obtain ⟨K,k,h⟩ := getRecordGuards_meter_physical c j
  refine ⟨K+1,k+1,by omega,by omega,?_⟩
  intro D p M E U L hs hm hr hL hw hrows
  apply (h D M E L hL ?_ ?_).trans
  · exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (Nat.pow_le_pow_right hL (by omega))
  · apply (typed_directory_length D p hr).trans
    have hW := words_length_from_static D p hs hm
    calc _ ≤ 300*((8*A+4)*(M+1)^2)*(B*L^j) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hW) hw
         _ = c₁*(M+1)^2*L^j := by dsimp [c₁]; ring
         _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul (le_max_left ..) (Nat.pow_le_pow_left (by omega) _))
  · intro r hx
    apply (rowInputs_of_fields D p hr hrows r hx).trans
    calc _ ≤ (64*R+3)*(B*L^j) := Nat.mul_le_mul_left _ hw
         _ = c₂*L^j := (Nat.mul_assoc ..).symm
         _ ≤ c*L^j := Nat.mul_le_mul_right _ (le_max_right ..)

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellEmitListCost.lean
section

/-! # Native costs of compact record-list emitters

The original environment and list are retained through tabulation. Each actual
element is printed once, and the installed word concatenator sees the encoded
list of those emitted fragments.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram ExactQuantumFactoring.BitStackProgram.Procedure

variable {A B : Type} {ea : A → List Bool} {eb : B → List Bool}

private def mapWork (x : A) (rows : List B) (C L : ℕ) :=
  C+((prodCode ea (listCode eb) (x,rows)).length+1)^9+
    (tabSpan (prodCode ea (listCode eb)) rows.length (x,rows) L)^2+1

private theorem flatten_meter {xs : List (List Bool)} {N S L : ℕ}
    (hn : xs.length = N) (hL : ∀ w ∈ xs, w.length ≤ L)
    (hs : (N+1)*(L+1)+1 ≤ S) :
    listJoinWords.meter xs ≤ 16*(listJoinWords.bound.eval 1+1)*S^2 := by
  have h := listCode_length_map_bound (id : List Bool → List Bool) id xs L hL
  simp only [id_eq,List.map_id_fun,hn] at h
  have hnle : N*(L+1) ≤ (N+1)*(L+1) := Nat.mul_le_mul_right _ (Nat.le_succ N)
  rw [show 2*L+2=2*(L+1) by ring,Nat.mul_left_comm N 2] at h
  have sq := Nat.pow_le_pow_left (by omega : (listCode id xs).length+1 ≤ 3*S) 2
  rw [Nat.mul_pow] at sq
  have cost := (cost_listJoinWords xs).trans (Nat.mul_le_mul_left _ sq)
  have hflat := flatten_length_le_code xs
  have ssq : S ≤ S^2 := by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ S) (show 1 ≤ 2 by decide)
  simp only [meter,id_eq]
  rw [Nat.mul_assoc,Nat.add_mul,Nat.one_mul]
  rw [show listJoinWords.bound.eval 1*(3^2*S^2) = 9*(listJoinWords.bound.eval 1*S^2) by ring] at cost
  omega

private theorem map_then_join {rows : A → List B} {words : A × List B → List (List Bool)}
    (hl : Procedure ea (listCode eb) rows) (p : Procedure (prodCode ea (listCode eb)) (listCode id) words)
    (x : A) {K C L : ℕ} (hnum : (words (x,rows x)).length = (rows x).length)
    (hout : ∀ w ∈ words (x,rows x), w.length ≤ L)
    (hcall : p.cost (x,rows x) ≤ K*((rows x).length+1)*(mapWork (ea := ea) (eb := eb) x (rows x) C L)) :
    (listJoinWords.comp (p.comp ((identity ea).pair hl))).meter x ≤
      (10^14*(K+1)*(listJoinWords.bound.eval 1+1))*
      (hl.meter x+((rows x).length+1)*(mapWork (ea := ea) (eb := eb) x (rows x) C L)) := by
  let env := (x,rows x)
  let N := (rows x).length
  let raw := (prodCode ea (listCode eb) env).length
  let S := tabSpan (prodCode ea (listCode eb)) N env L
  let V := mapWork (ea := ea) (eb := eb) x (rows x) C L
  let U := hl.meter x + (N+1)*V
  let J := listJoinWords.bound.eval 1+1
  let arg := (identity ea).pair hl
  let m := p.comp arg
  have hraw : raw+1 ≤ V := by
    have h : raw+1 ≤ (raw+1)^9 := Nat.le_self_pow (by decide) _
    change raw+1 ≤ C+(raw+1)^9+S^2+1
    omega
  have hsq : S^2 ≤ V := by change _ ≤ C+(raw+1)^9+S^2+1; omega
  have hnV : V ≤ (N+1)*V := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hu : (N+1)*V ≤ U := by dsimp [U]; omega
  have harg : (ea x).length+1 ≤ raw+1 := by
    simp only [raw,env,prodCode,pairBits_length]; omega
  have hK : 0 < K+1 := Nat.succ_pos K
  have hJ : 0 < J := Nat.succ_pos _
  have hkU : U ≤ (K+1)*J*U := Nat.le_mul_of_pos_left _ (Nat.mul_pos hK hJ)
  have hC : p.cost env ≤ (K+1)*J*U := by
    apply hcall.trans
    change K*(N+1)*V ≤ _
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul _ hu
    exact (Nat.le_succ K).trans (Nat.le_mul_of_pos_right _ hJ)
  have hlen := p.output_length_le_cost env
  have hp : p.meter env ≤ 4*((K+1)*J*U) := by
    change p.cost env+raw+(listCode id (words env)).length+1 ≤ _
    change _ ≤ raw+p.cost env at hlen
    omega
  have hs : (N+1)*(L+1)+1 ≤ S := by dsimp [S,tabSpan]; omega
  have hj := flatten_meter hnum hout hs
  change listJoinWords.meter (words env) ≤ 16*J*S^2 at hj
  have hjsq : J*S^2 ≤ (K+1)*J*U := by
    calc _ ≤ J*U := Nat.mul_le_mul_left _ (hsq.trans (hnV.trans hu))
         _ ≤ (K+1)*(J*U) := Nat.le_mul_of_pos_left _ hK
         _ = _ := (Nat.mul_assoc ..).symm
  have hid := meter_identity ea x
  have hi := meter_pair (identity ea) hl x
  have hm := meter_comp p arg x
  have hf := meter_comp listJoinWords m x
  change arg.meter x ≤ _ at hi
  change m.meter x ≤ 6*(arg.meter x+p.meter env) at hm
  change (listJoinWords.comp m).meter x ≤ 6*(m.meter x+listJoinWords.meter (words env)) at hf
  change (listJoinWords.comp m).meter x ≤ (10^14*(K+1)*J)*U
  have hhl : hl.meter x ≤ U := by dsimp [U]; omega
  rw [show (10^14*(K+1)*J)*U = 10^14*((K+1)*J*U) by ring]
  rw [Nat.mul_assoc] at hj
  omega

/-- True child bounds at the actual stored entries suffice for the nonindexed
record compiler. The list argument is evaluated once before mapping. -/
theorem meter_flatMapList (ea : A → List Bool) (eb : B → List Bool) (d : B) :
    ∃ P : ℕ, ∀ {rows : A → List B} {f : A → B → List Bool}
      (hl : Procedure ea (listCode eb) rows) (hf : Procedure (prodCode ea eb) id (fun z => f z.1 z.2))
      (x : A) {L C : ℕ},
      (∀ b ∈ rows x, (f x b).length ≤ L) → (∀ b ∈ rows x, hf.cost (x,b) ≤ C) →
      (flatMapList d hl hf).meter x ≤ P*(hl.meter x+((rows x).length+1)*
        (C+((prodCode ea (listCode eb) (x,rows x)).length+1)^9+
        (tabSpan (prodCode ea (listCode eb)) (rows x).length (x,rows x) L)^2+1)) := by
  obtain ⟨K,hK⟩ := cost_listMapWith ea eb (id : List Bool → List Bool) d []
  refine ⟨10^14*(K+1)*(listJoinWords.bound.eval 1+1),?_⟩
  intro rows f hl hf x L C hL hC
  let p := listMapWith d [] hf
  have h := hK hf (x,rows x) hL hC
  unfold flatMapList
  rw [meter_congrFun]
  apply map_then_join (K := K) (C := C) (L := L) hl p x (List.length_map ..) _ h
  intro w hw
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hw
  exact hL b hb

/-- The indexed compiler visits each stored record with its original ordinal.
Only the output length and clock at these specific child arguments are charged. -/
theorem meter_flatMapIdxList (ea : A → List Bool) (eb : B → List Bool) (d : B) :
    ∃ P : ℕ, ∀ {rows : A → List B} {f : A → ℕ → B → List Bool}
      (hl : Procedure ea (listCode eb) rows)
      (hf : Procedure (prodCode ea (prodCode Nat.bits eb)) id (fun z => f z.1 z.2.1 z.2.2))
      (x : A) {L C : ℕ},
      (∀ i : Fin (rows x).length, (f x i (rows x)[i]).length ≤ L) →
      (∀ i : Fin (rows x).length, hf.cost (x,i.val,(rows x)[i]) ≤ C) →
      (flatMapIdxList d hl hf).meter x ≤ P*(hl.meter x+((rows x).length+1)*
        (C+((prodCode ea (listCode eb) (x,rows x)).length+1)^9+
        (tabSpan (prodCode ea (listCode eb)) (rows x).length (x,rows x) L)^2+1)) := by
  obtain ⟨K,hK⟩ := cost_listMapIdxWith ea eb (id : List Bool → List Bool) d []
  refine ⟨10^14*(K+1)*(listJoinWords.bound.eval 1+1),?_⟩
  intro rows f hl hf x L C hL hC
  let p := listMapIdxWith d [] hf
  have h := hK hf (x,rows x) hL hC
  apply map_then_join (K := K) (C := C) (L := L) hl p x (List.length_mapIdx ..) _ h
  intro w hw
  have e := List.mem_iff_getElem.mp hw
  obtain ⟨i,hi,rfl⟩ := e
  have ht : i < (rows x).length := by simpa using hi
  rw [List.getElem_mapIdx]
  exact hL ⟨i,ht⟩

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellEmitSequenceCost.lean
section

/-! # Indexed command sequences on the actual native compiler -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram ExactQuantumFactoring.BitStackProgram.Procedure

/-- A sequence printer invokes its actual row printer once per stored row. Only the
compact printed word of each row is retained, before their final concatenation. -/
theorem meter_sequenceMapIdx {A B : Type} (ea : A → List Bool) (eb : B → List Bool) (d : B) :
    ∃ K : ℕ, ∀ {rows : A → List B} {f : A → ℕ → B → Stmt}
      (hl : Procedure ea (listCode eb) rows)
      (hf : Statement (prodCode ea (prodCode Nat.bits eb)) (fun z => f z.1 z.2.1 z.2.2))
      (x : A) {L C : ℕ},
      (∀ i : Fin (rows x).length, (CellMacro.Generator.serialized 8 (f x i (rows x)[i])).length ≤ L) →
      (∀ i : Fin (rows x).length, hf.cost (x,i.val,(rows x)[i]) ≤ C) →
      (sequenceMapIdx d hl hf).meter x ≤ K*(hl.meter x+((rows x).length+1)*
        (C+((prodCode ea (listCode eb) (x,rows x)).length+1)^9+
        (tabSpan (prodCode ea (listCode eb)) (rows x).length (x,rows x) L)^2+1)) := by
  obtain ⟨K,hK⟩ := meter_flatMapIdxList ea eb d
  refine ⟨K,?_⟩
  intro rows f hl hf x L C hL hC
  unfold sequenceMapIdx
  rw [meter_congrFun]
  exact hK (f:=fun x i b => CellMacro.Generator.serialized 8 (f x i b)) hl hf x hL hC

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellSubtotalEmitCost.lean
section

/-! # Aggregate native clock of the reported subtotal pass

The indexed mapper is charged at the actual list entries. The retained output of
one pass over all boxes is bounded by the compact serialization of the complete
directory, independently of the time spent computing that output. This avoids
squaring the exponent of the inner box scan.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram CellMacro.Generator

private theorem reports_length (D : Directory) : (reportsCode D.reportedCounts).length ≤ (Typed.directory D).length := by
  simp only [Typed.directory,prodCode,pairBits_length,reportsCode]
  omega

private noncomputable def reportSource := getReports.comp (Procedure.identity Typed.directory)

private theorem reportSource_meter (D : Directory) :
    reportSource.meter D ≤ (reportSource.bound.eval 1+3)*((Typed.directory D).length+1) := by
  have h := reportSource.cost_pow D (d := 1) (by unfold reportSource; cqf_degree)
  have hr := reports_length D
  rw [pow_one] at h
  change reportSource.cost D + (Typed.directory D).length + (reportsCode D.reportedCounts).length+1 ≤ _
  rw [Nat.add_mul]; omega

set_option maxHeartbeats 2000000 in
/-- One additional factor of the local load pays for all reported IDs. The input,
output and report-count bounds come from the compact directory. The child meter
is evaluated only on reports that occur, including zero and empty counts. -/
theorem subtotalGuards_meter_of_rows (B e j : ℕ) (he : 18 ≤ e) :
    ∃ K : ℕ, ∀ (D : Directory) (p X L : ℕ), 1 ≤ X → 1 ≤ L →
      D.reportedCounts.length ≤ B*X → (Typed.directory D).length ≤ B*X^2*L^j →
      (serialized 8 (D.program p)).length ≤ B*X^2*L^j →
      (∀ i : Fin D.reportedCounts.length, reportRow.meter (D,i.val,D.reportedCounts[i]) ≤ B*X^e*L^j) →
      (subtotalGuardsStmt (Procedure.identity Typed.directory)).meter D ≤ K*X^(e+1)*L^(j*9) := by
  obtain ⟨Q,hQ⟩ := meter_sequenceMapIdx Typed.directory Typed.naturals []
  let A := B+1
  let G := reportSource.bound.eval 1+3
  let C := B+(4*A)^9+(8*A^2)^2+1
  refine ⟨Q*(G*A+A*C),?_⟩
  intro D p X L hX hL hn hd hp hr
  let Y := L^j
  let Z := X^e*Y^9
  let n := D.reportedCounts.length
  let raw := (prodCode Typed.directory reportsCode (D,D.reportedCounts)).length
  let words := B*X^2*Y
  let span := Procedure.tabSpan (prodCode Typed.directory reportsCode) n (D,D.reportedCounts) words
  have hA : 1 ≤ A := Nat.succ_pos _
  have hY : 1 ≤ Y := Nat.one_le_pow j L hL
  have hZ : 1 ≤ Z := Nat.mul_pos (Nat.one_le_pow _ _ hX) (Nat.one_le_pow _ _ hY)
  have hpow (k q : ℕ) (hk : k ≤ e) (hq : q ≤ 9) : X^k*Y^q ≤ Z :=
    Nat.mul_le_mul (Nat.pow_le_pow_right hX hk) (Nat.pow_le_pow_right hY hq)
  have hxy : 1 ≤ X^2*Y := Nat.mul_pos (Nat.one_le_pow _ _ hX) hY
  have hw : words+1 ≤ A*(X^2*Y) := by
    dsimp [words,A]
    rw [Nat.succ_mul,Nat.mul_assoc]
    omega
  have hnm : n+1 ≤ A*X := by
    change D.reportedCounts.length+1 ≤ (B+1)*X
    rw [Nat.succ_mul]; omega
  have hraw : raw+1 ≤ (4*A)*(X^2*Y) := by
    have hv := reports_length D
    change (Typed.directory D).length ≤ words at hd
    simp only [raw,prodCode,pairBits_length]
    rw [Nat.mul_assoc]
    omega
  have hspan : span ≤ (8*A^2)*(X^3*Y) := by
    have hpair := Nat.mul_le_mul hnm hw
    rw [show (A*X)*(A*(X^2*Y)) = A^2*(X^3*Y) by ring] at hpair
    have h₀ : A*(X^2*Y) ≤ A^2*(X^3*Y) := Nat.mul_le_mul (Nat.le_self_pow (by decide) _)
      (Nat.mul_le_mul_right Y (Nat.pow_le_pow_right hX (by decide)))
    have h₁ : A*X ≤ A^2*(X^3*Y) := by
      apply Nat.mul_le_mul (Nat.le_self_pow (by decide) _)
      exact (Nat.le_self_pow (by decide) X).trans (Nat.le_mul_of_pos_right _ hY)
    change raw+n+(n+1)*(words+1)+1 ≤ _
    rw [Nat.mul_assoc] at hraw ⊢
    omega
  have h₀ : B*X^e*Y ≤ B*Z := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by simpa using hpow e 1 le_rfl (by decide))
  have h₁ : (raw+1)^9 ≤ (4*A)^9*Z := by
    apply (Nat.pow_le_pow_left hraw 9).trans
    rw [Nat.mul_pow (4*A) (X^2*Y), Nat.mul_pow (X^2) Y,← Nat.pow_mul]
    exact Nat.mul_le_mul_left _ (hpow 18 9 he le_rfl)
  have h₂ : span^2 ≤ (8*A^2)^2*Z := by
    apply (Nat.pow_le_pow_left hspan 2).trans
    rw [Nat.mul_pow (8*A^2) (X^3*Y),Nat.mul_pow (X^3) Y,← Nat.pow_mul]
    exact Nat.mul_le_mul_left _ (hpow 6 2 (by omega) (by decide))
  have hbody : B*X^e*Y+(raw+1)^9+span^2+1 ≤ C*Z := by
    dsimp [C]; rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.one_mul]; omega
  have hout (i : Fin n) : (serialized 8 (Gadget.row D i D.reportedCounts[i])).length ≤ words :=
    (reportRow_output_length D p i).trans hp
  have hchild (i : Fin n) : reportRow.cost (D,i.val,D.reportedCounts[i]) ≤ B*X^e*Y :=
    (Procedure.cost_le_meter _ _).trans (hr i)
  have htotal := hQ (f := Gadget.row) reportSource reportRow D hout hchild
  change (subtotalGuardsStmt (Procedure.identity Typed.directory)).meter D ≤
    Q*(reportSource.meter D+(n+1)*(B*X^e*Y+(raw+1)^9+span^2+1)) at htotal
  have hprep := reportSource_meter D
  have hdir : (Typed.directory D).length+1 ≤ A*Z :=
    (Nat.add_le_add_right hd 1).trans (hw.trans (Nat.mul_le_mul_left _ (by simpa using hpow 2 1 (by omega) (by decide))))
  have hprep' := hprep.trans (Nat.mul_le_mul_left G hdir)
  have hpre : G*(A*Z) ≤ G*A*(X*Z) := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hX)
  have hrows := Nat.mul_le_mul hnm hbody
  rw [show (A*X)*(C*Z) = A*C*(X*Z) by ring] at hrows
  apply htotal.trans
  have hsum := Nat.add_le_add (hprep'.trans hpre) hrows
  rw [← Nat.add_mul] at hsum
  calc _ ≤ Q*((G*A+A*C)*(X*Z)) := Nat.mul_le_mul_left _ hsum
       _ = _ := by dsimp [Z,Y]; rw [Nat.pow_succ, Nat.pow_mul]; ring

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellLocalBlockCost.lean
section

/-! # Sharp native cost of printing one prepared private box

The box is traversed once in factor order. Only the one-copy bodies are printed under
the loop header. At each ordinal the call sends the prepared scalar header and that
factor's own table to the local printer.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit.Local

open ExactQuantumFactoring.BitStackProgram
open CellMacro.Generator (serialized)

private abbrev ctxCode := prodCode paramsCode fieldsCode
private abbrev tailCode := prodCode Nat.bits (listCode Typed.factor)

private noncomputable abbrev copiesP :=
  (Procedure.first Nat.bits (listCode Typed.factor)).comp (Procedure.second ctxCode tailCode)

private noncomputable abbrev factorsP :=
  (Procedure.second Nat.bits (listCode Typed.factor)).comp (Procedure.second ctxCode tailCode)

private theorem fields_read (x : BlockData) : copiesP.meter x ≤ 4000*((blockDataCode x).length+1) ∧
    factorsP.meter x ≤ 4000*((blockDataCode x).length+1) := by
  have h := Procedure.meter_second ctxCode tailCode x
  have c := Procedure.meter_first Nat.bits (listCode Typed.factor) x.2
  have f := Procedure.meter_second Nat.bits (listCode Typed.factor) x.2
  have hc := Procedure.meter_comp (Procedure.first Nat.bits (listCode Typed.factor)) (Procedure.second ctxCode tailCode) x
  have hf := Procedure.meter_comp (Procedure.second Nat.bits (listCode Typed.factor)) (Procedure.second ctxCode tailCode) x
  change copiesP.meter x ≤ 6*(_+(Procedure.first Nat.bits (listCode Typed.factor)).meter x.2) at hc
  change factorsP.meter x ≤ 6*(_+(Procedure.second Nat.bits (listCode Typed.factor)).meter x.2) at hf
  change _ ≤ 300*((blockDataCode x).length+1) at h
  have hw : (tailCode x.2).length ≤ (blockDataCode x).length := by
    simp only [blockDataCode,tailCode,prodCode,pairBits_length]; omega
  change _ ≤ 10*((tailCode x.2).length+1) at c
  change _ ≤ 300*((tailCode x.2).length+1) at f
  omega

set_option maxHeartbeats 2400000 in
/-- A prepared block costs one indexed traversal of its one-copy factor list.
The separate input-sensitive local printer bound is required only for the factors
actually present at their real ordinals. -/
theorem blockPrinter_meter (mode : Pass) : ∃ K : ℕ, ∀ (x : BlockData) (P : ℕ),
    (∀ i : Fin x.2.2.length, (printer mode).meter (x.1,i.val,(x.2.2[i.val]'i.isLt)) ≤ P) →
    (blockPrinter mode).meter x ≤ K*(x.2.2.length+1)*((blockDataCode x).length+1)^9*(P+1)^2 := by
  obtain ⟨I,item⟩ := itemPacket_measured
  obtain ⟨M,seqBound⟩ := meter_sequenceMapIdx blockDataCode Typed.factor (Factor.truth [] [])
  let row := (printer mode).comp itemPacket
  let tree := fun (b : BlockData) (j : ℕ) (f : Factor) => body mode b.1.1 f
    (index (b.1,j,f) 0) (offset (b.1,j,f) 0) (.index 0)
  let cmds := sequenceMapIdx (f:=tree) (.truth [] []) factorsP row
  let overhead := 48*I+4^9+4043
  -- Keep the fixed layout bound abstract during arithmetic normalization.
  obtain ⟨layout, hlayout⟩ : ∃ t : ℕ, layoutSize (.lit 0) ≤ t := ⟨_, le_rfl⟩
  let hdr := 10^19*(4001+layout)
  refine ⟨10^20*(hdr+M*overhead+1),?_⟩
  intro x P hP
  let S := (blockDataCode x).length+1
  let N := x.2.2.length
  let D := S^9*(P+1)^2
  let Z := (N+1)*D
  let R := prodCode blockDataCode (listCode Typed.factor)
  have hs : 0 < S := Nat.zero_lt_succ _
  have hlist : (listCode Typed.factor x.2.2).length+1 ≤ S := by
    simp only [S,blockDataCode,prodCode,pairBits_length]; omega
  have hn : N+1 ≤ S := by have := list_length_le_code Typed.factor x.2.2; dsimp [N]; omega
  have hraw : (R (x,x.2.2)).length+1 ≤ 4*S := by
    change (pairBits (blockDataCode x) (listCode Typed.factor x.2.2)).length+1 ≤ _
    rw [pairBits_length]
    dsimp only [S] at hlist ⊢; omega
  have hw (i : Fin x.2.2.length) :
      (prodCode blockDataCode (prodCode Nat.bits Typed.factor) (x,i.val,(x.2.2[i.val]'i.isLt))).length+1 ≤ 8*S := by
    have hb : i.val.bits.length ≤ i.val := by rw [Nat.size_eq_bits_len]; exact Nat.size_le.mpr Nat.lt_two_pow_self
    have ht := code_le_of_mem Typed.factor (List.getElem_mem (l:=x.2.2) i.isLt)
    have hi := i.isLt
    change (pairBits (blockDataCode x) (pairBits i.val.bits (Typed.factor (x.2.2[i.val]'i.isLt)))).length+1 ≤ _
    rw [pairBits_length,pairBits_length]
    dsimp only [S] at hn hlist ⊢; omega
  let C := 6*(8*I*S+P)
  have rcost (i : Fin x.2.2.length) : row.cost (x,i.val,(x.2.2[i.val]'i.isLt)) ≤ C := by
    have it := (item (x,i.val,(x.2.2[i.val]'i.isLt))).trans (by
      simpa only [pow_one] using Nat.mul_le_mul_left I (hw i))
    have hp := hP i
    have hm := Procedure.meter_comp (printer mode) itemPacket (x,i.val,(x.2.2[i.val]'i.isLt))
    change row.meter (x,i.val,(x.2.2[i.val]'i.isLt)) ≤ 6*(itemPacket.meter (x,i.val,(x.2.2[i.val]'i.isLt))+
      (printer mode).meter (x.1,i.val,(x.2.2[i.val]'i.isLt))) at hm
    change itemPacket.meter (x,i.val,(x.2.2[i.val]'i.isLt)) ≤ I*(8*S) at it
    apply (Procedure.cost_le_meter ..).trans hm |>.trans
    rw [show C=6*(I*(8*S)+P) by dsimp [C]; ring]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add it hp)
  have rout (i : Fin x.2.2.length) : (serialized 8 (tree x i (x.2.2[i.val]'i.isLt))).length ≤ P := by
    have h := Procedure.words_le_meter (printer mode) (x.1,i.val,(x.2.2[i.val]'i.isLt))
    change _+(serialized 8 (tree x i (x.2.2[i.val]'i.isLt))).length+1 ≤ _ at h
    have := hP i
    omega
  have seq := seqBound (f:=tree) factorsP row x rout rcost
  change cmds.meter x ≤ M*(factorsP.meter x+(N+1)*(C+((R (x,x.2.2)).length+1)^9+
    (Procedure.tabSpan R N (x,x.2.2) P)^2+1)) at seq
  have sD : S ≤ D := (show S ≤ S^9 from by simpa only [pow_one] using (Nat.pow_le_pow_right hs (show 1 ≤ 9 by decide))).trans
    (Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos P) _))
  have powD : S^9 ≤ D := Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos P) _)
  have pD : P+1 ≤ D := (show P+1 ≤ (P+1)^2 from by simpa only [pow_one] using (Nat.pow_le_pow_right (Nat.succ_pos P) (show 1 ≤ 2 by decide))).trans
    (Nat.le_mul_of_pos_left _ (pow_pos hs _))
  have hC : C ≤ (48*I+6)*D := by
    have hi := Nat.mul_le_mul_left I sD
    dsimp [C]
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc]
    omega
  have hR : ((R (x,x.2.2)).length+1)^9 ≤ 4^9*D := by
    have h := Nat.pow_le_pow_left hraw 9
    rw [Nat.mul_pow] at h
    exact h.trans (Nat.mul_le_mul_left _ powD)
  have hS : Procedure.tabSpan R N (x,x.2.2) P ≤ 6*(S*(P+1)) := by
    have hmul := Nat.mul_le_mul_right (P+1) hn
    have hle : S ≤ S*(P+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos P)
    unfold Procedure.tabSpan; omega
  have hS2 : (Procedure.tabSpan R N (x,x.2.2) P)^2 ≤ 36*D := by
    calc _ ≤ (6*(S*(P+1)))^2 := Nat.pow_le_pow_left hS 2
         _ = 36*(S^2*(P+1)^2) := by ring
         _ ≤ 36*D := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hs (by decide)))
  have dpos : 1 ≤ D := hs.trans_le sD
  have dZ : D ≤ Z := Nat.le_mul_of_pos_left _ (Nat.succ_pos N)
  have hx := fields_read x
  have hv : C+((R (x,x.2.2)).length+1)^9+(Procedure.tabSpan R N (x,x.2.2) P)^2+1
      ≤ (48*I+4^9+43)*D := by
    simp only [Nat.add_mul] at hC ⊢
    norm_num at hR ⊢
    omega
  have hsum := Nat.mul_le_mul_left (N+1) hv
  rw [Nat.mul_left_comm (N+1) (48*I+4^9+43) D] at hsum
  change _ ≤ (48*I+4^9+43)*Z at hsum
  have hf : factorsP.meter x ≤ 4000*Z := hx.2.trans (Nat.mul_le_mul_left _ (sD.trans dZ))
  have hv' : factorsP.meter x+(N+1)*(C+((R (x,x.2.2)).length+1)^9+(Procedure.tabSpan R N (x,x.2.2) P)^2+1)
      ≤ overhead*Z := by dsimp [overhead]; simp only [Nat.add_mul] at hsum ⊢; omega
  have hc := seq.trans (Nat.mul_le_mul_left M hv')
  have hl : addrMeter (litAddr copiesP) x ≤ 10^19*(copiesP.meter x + layout + 1) :=
    (meter_litAddr copiesP x).trans (Nat.mul_le_mul_left _
      (Nat.add_le_add_right (Nat.add_le_add_left hlayout _) _))
  have cp := hx.1.trans (Nat.mul_le_mul_left 4000 (sD.trans dZ))
  have hhdr : addrMeter (litAddr copiesP) x ≤ hdr*Z := by
    have hsmall := Nat.le_mul_of_pos_right layout (dpos.trans dZ)
    dsimp [hdr]
    simp only [Nat.mul_assoc,Nat.add_mul]
    omega
  have hloop := meter_loopStmt (litAddr copiesP) cmds x
  change (blockPrinter mode).meter x ≤ 10^20*(addrMeter (litAddr copiesP) x+cmds.meter x+1) at hloop
  apply hloop.trans
  have hb : addrMeter (litAddr copiesP) x+cmds.meter x+1 ≤ (hdr+M*overhead+1)*Z := by
    rw [← Nat.mul_assoc] at hc
    simp only [Nat.add_mul,Nat.one_mul]; omega
  calc 10^20*(addrMeter (litAddr copiesP) x+cmds.meter x+1) ≤ 10^20*((hdr+M*overhead+1)*Z) := Nat.mul_le_mul_left _ hb
       _ = _ := by dsimp only [Z,D,N,S]; simp only [Nat.mul_assoc]

end CellSparse.Packet.Emit.Local

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellLocalFragmentCost.lean
section

/-! # Native per-box factor-template costs on the actual local packet

Local computation pays a polynomial in binary metadata widths. Repeated box copies are
represented by a single binary loop bound. The cost for assembling the factor list is a
ninth-degree polynomial in the size of the actual one-copy block, times its factor count.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit.Local

open ExactQuantumFactoring.BitStackProgram

/-- The local input passed to the factor at its original one-copy ordinal. -/
abbrev factorAt (b : BlockArg) (i : Fin b.2.2.factors.length) : Input :=
  ((prepare b).1,i.val,b.2.2.factors[i])

/-- Complete actual cost of preparing and printing a block. The bound on child calls is
separate from the encoded size, so directory traversal is never substituted into the clock
of a per-factor table printer. -/
theorem fragment_meter (mode : Pass) : ∃ K : ℕ, ∀ (b : BlockArg) (P : ℕ),
    (∀ i, (printer mode).meter (factorAt b i) ≤ P) →
    (fragment mode).meter b ≤ K*(b.2.2.factors.length+1)*((blockArgCode b).length+1)^9*(P+1)^2 := by
  obtain ⟨K₁,prep⟩ := prepareBlock_measured
  obtain ⟨K₂,print⟩ := blockPrinter_meter mode
  refine ⟨6*(K₁+K₂*8^9),fun b P child => ?_⟩
  let n := b.2.2.factors.length+1
  let S := (blockArgCode b).length+1
  let F := P+1
  have hc := print (prepare b) P child
  have hp := prep b
  change prepareBlock.meter b ≤ K₁*S^4 at hp
  change (blockPrinter mode).meter (prepare b) ≤ K₂*n*((blockDataCode (prepare b)).length+1)^9*F^2 at hc
  have hl := Nat.pow_le_pow_left (prepare_length b) 9
  change ((blockDataCode (prepare b)).length+1)^9 ≤ (8*S)^9 at hl
  have hs : S^4 ≤ S^9 := Nat.pow_le_pow_right (by dsimp [S]; omega) (by decide)
  have hpad : S^9 ≤ n*S^9*F^2 := by
    have hn : 1 ≤ n := by dsimp [n]; omega
    have hF : 1 ≤ F^2 := Nat.one_le_pow _ _ (by dsimp [F]; omega)
    simpa only [Nat.one_mul,Nat.mul_one] using (Nat.mul_le_mul (Nat.mul_le_mul_right (S^9) hn) hF)
  have a : prepareBlock.meter b ≤ K₁*(n*S^9*F^2) :=
    hp.trans (Nat.mul_le_mul_left _ (hs.trans hpad))
  have c : (blockPrinter mode).meter (prepare b) ≤ (K₂*8^9)*(n*S^9*F^2) := by
    apply hc.trans
    calc K₂*n*((blockDataCode (prepare b)).length+1)^9*F^2 ≤ K₂*n*(8*S)^9*F^2 := by gcongr
         _ = _ := by ring
  unfold fragment
  rw [Procedure.meter_congrFun]
  apply (Procedure.meter_comp _ _ b).trans
  calc 6*(prepareBlock.meter b+(blockPrinter mode).meter (prepare b)) ≤
        6*(K₁*(n*S^9*F^2)+(K₂*8^9)*(n*S^9*F^2)) := Nat.mul_le_mul_left _ (Nat.add_le_add a c)
       _ = _ := by dsimp [n,S,F]; ring

private theorem fragment_power (mode : Pass) (H j : ℕ) : ∃ K : ℕ, ∀ (W : ℕ) (b : BlockArg),
    (∀ i, (printer mode).meter (factorAt b i) ≤ H*(W+1)^j) →
    (fragment mode).meter b ≤ K*(b.2.2.factors.length+1)*((blockArgCode b).length+1)^9*(W+1)^(2*j) := by
  obtain ⟨K,frag⟩ := fragment_meter mode
  refine ⟨K*(H+1)^2,fun W b child => ?_⟩
  let P := H*(W+1)^j
  have hp : P+1 ≤ (H+1)*(W+1)^j := by
    have hpow : 1 ≤ (W+1)^j := Nat.one_le_pow _ _ (by omega)
    dsimp [P]
    rw [Nat.add_mul,Nat.one_mul]
    omega
  apply (frag b P child).trans
  calc K*(b.2.2.factors.length+1)*((blockArgCode b).length+1)^9*(P+1)^2 ≤
        K*(b.2.2.factors.length+1)*((blockArgCode b).length+1)^9*((H+1)*(W+1)^j)^2 := by gcongr
       _ = _ := by rw [Nat.mul_pow,← pow_mul,Nat.mul_comm j 2]; ring

/-- The bound in the binary field width accommodates global identifiers of arbitrary
magnitude. Only the actual lengths of their transported words enter the local printer. -/
theorem fragment_meter_fields_width (mode : Pass) (A : ℕ) : ∃ C j : ℕ, ∀ (U : ℕ) (b : BlockArg),
    (∀ i, ScalarFields (factorAt b i) U) →
    (∀ f ∈ b.2.2.factors, FactorFields f U ∧ f.TableBound A) →
    (fragment mode).meter b ≤ C*(b.2.2.factors.length+1)*((blockArgCode b).length+1)^9*(U.size+1)^j := by
  obtain ⟨H,j,perSite⟩ := printer_meter_fields_width mode A
  obtain ⟨C,bound⟩ := fragment_power mode H j
  refine ⟨C,2*j,fun U b hs hf => bound U.size b ?_⟩
  intro i
  have h := hf b.2.2.factors[i] (List.getElem_mem ..)
  exact perSite (factorAt b i) U (hs i) h.1 h.2

/-- At each fixed table arity and row bound, polynomially bounded binary scalars give a
polylogarithmic factor in the input order. The exponent in the block's own encoded size is
uniform over the three passes. -/
theorem fragment_meter_polynomial_fields (mode : Pass) (A B k : ℕ) : ∃ C j : ℕ, ∀ (n U : ℕ) (b : BlockArg),
    U ≤ B*(n+2)^k →
    (∀ i, ScalarFields (factorAt b i) U) →
    (∀ f ∈ b.2.2.factors, FactorFields f U ∧ f.TableBound A) →
    (fragment mode).meter b ≤ C*(b.2.2.factors.length+1)*((blockArgCode b).length+1)^9*(n.size+1)^j := by
  obtain ⟨H,j,perSite⟩ := printer_meter_polynomial_fields mode A B k
  obtain ⟨C,bound⟩ := fragment_power mode H j
  refine ⟨C,2*j,fun n U b hu hs hf => bound n.size b ?_⟩
  intro i
  have h := hf b.2.2.factors[i] (List.getElem_mem ..)
  exact perSite n U _ hu (hs i) h.1 h.2

end CellSparse.Packet.Emit.Local

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellBoxMapMeter.lean
section

/-! # Metering compact reference lookup on the true input and output table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackProcedure

open _root_.OAI.ExactQuantumFactoring _root_.OAI.ExactQuantumFactoring.BitStackProgram
open _root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure

variable {A B T I : Type} {ea : A → List Bool} {eb : B → List Bool}
variable {et : T → List Bool} {f : A → B → T}

/-- Mapping compact references costs at most one degree more than the indexed
lookup. The state that stores output prefixes is charged at their true word lengths. -/
theorem measured_listMapWith (d : B) (e : T)
    (p : Procedure (prodCode ea eb) et (fun y => f y.1 y.2))
    (arg : I → A × List B) (s : I → ℕ) {K H : ℕ}
    (hsize : ∀ i, (prodCode ea (listCode eb) (arg i)).length +
      (listCode et ((arg i).2.map (f (arg i).1))).length + 1 ≤ H*(s i+1))
    (hchild : ∀ i, ∀ b ∈ (arg i).2, p.cost ((arg i).1,b) ≤ K*(s i+1)^9) :
    Measured s 10 (listMapWith d e p) arg := by
  obtain ⟨Q,hQ⟩ := cost_listMapWith (ea:=ea) (eb:=eb) et d e
  let R := 3*(H+1)+(H+1)^2
  refine ⟨Q*(H+1)*(K+H^9+R^2+1)+H,fun i => ?_⟩
  let x := arg i
  let t := s i+1
  let a := (prodCode ea (listCode eb) x).length
  let z := (listCode et (x.2.map (f x.1))).length
  let n := x.2.length
  have ht : 1 ≤ t := Nat.succ_le_succ (Nat.zero_le _)
  have hs : a+z+1 ≤ H*t := hsize i
  have hn : n ≤ a := by
    have := list_length_le_code eb x.2
    simp only [n,a,prodCode,pairBits_length]
    omega
  have hz (b : B) (hb : b ∈ x.2) : (et (f x.1 b)).length ≤ z :=
    code_le_of_mem et (List.mem_map_of_mem hb)
  have hcost := hQ p x hz (hchild i)
  have hn' : n+1 ≤ (H+1)*t := by rw [Nat.add_mul,Nat.one_mul]; omega
  have hz' : z+1 ≤ (H+1)*t := by rw [Nat.add_mul,Nat.one_mul]; omega
  have h₁ : a+1 ≤ H*t := by omega
  have ha := Nat.pow_le_pow_left h₁ 9
  rw [Nat.mul_pow] at ha
  have h₂ : t ≤ t^2 := by simpa only [pow_one] using Nat.pow_le_pow_right ht (show 1 ≤ 2 by decide)
  have h₃ : (H+1)*t ≤ (H+1)*t^2 := Nat.mul_le_mul_left _ h₂
  have hprod := Nat.mul_le_mul hn' hz'
  rw [show ((H+1)*t)*((H+1)*t)=(H+1)^2*t^2 by ring] at hprod
  have hspan : tabSpan (prodCode ea (listCode eb)) n x z ≤ R*t^2 := by
    change a+n+(n+1)*(z+1)+1 ≤ (3*(H+1)+(H+1)^2)*t^2
    rw [Nat.add_mul (3*(H+1)) ((H+1)^2),Nat.mul_assoc 3 (H+1)]
    have hR : H*t ≤ (H+1)*t := Nat.mul_le_mul_right t (by omega)
    omega
  have hsp := Nat.pow_le_pow_left hspan 2
  rw [Nat.mul_pow,← pow_mul] at hsp
  have h₄ : t^(2*2) ≤ t^9 := Nat.pow_le_pow_right ht (by decide)
  have hsp' := hsp.trans (Nat.mul_le_mul_left _ h₄)
  have ht' : 1 ≤ t^9 := Nat.one_le_pow _ _ ht
  have hv : K*t^9+(a+1)^9+(tabSpan (prodCode ea (listCode eb)) n x z)^2+1 ≤
      (K+H^9+R^2+1)*t^9 := by
    simp only [Nat.add_mul,Nat.one_mul]
    omega
  have hfin := hcost.trans (Nat.mul_le_mul (Nat.mul_le_mul_left Q hn') hv)
  change _ ≤ Q*((H+1)*t)*((K+H^9+R^2+1)*t^9) at hfin
  rw [show Q*((H+1)*t)*((K+H^9+R^2+1)*t^9)=Q*(H+1)*(K+H^9+R^2+1)*t^10 by ring] at hfin
  change (listMapWith d e p).cost x+a+z+1 ≤ (Q*(H+1)*(K+H^9+R^2+1)+H)*t^10
  rw [Nat.add_mul]
  have ht₁ : t ≤ t^10 := by simpa only [pow_one] using Nat.pow_le_pow_right ht (show 1 ≤ 10 by decide)
  have hw := hs.trans (Nat.mul_le_mul_left H ht₁)
  omega

end StackProcedure

end BorderVNP
end Computability

namespace ExactQuantumFactoring.BitStackProgram.Procedure

export OAI.Computability.BorderVNP.StackProcedure (
  measured_listMapWith)

end ExactQuantumFactoring.BitStackProgram.Procedure
end OAI

end

-- OAI/Computability/BorderVNP/CellBoxResolutionMeter.lean
section

/-! # Physical clock for compact box reference resolution and prefix sums -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram
open private resolve resolveP blocks_eq from OAI.Computability.BorderVNP.CellProfileEmitRows
open private weights oneWeight sumBinary takeWeights from OAI.Computability.BorderVNP.CellProfileEmitRows

set_option maxRecDepth 35000
set_option maxHeartbeats 5000000

/-- The source directory and its resolved one-copy descriptors are the largest words
handled by the compact reference and prefix computations. -/
def blockSpan (D : Directory) := (Typed.directory D).length + (listCode blockCode D.blocks).length

private theorem refs_le (rs : List Record) :
    (listCode refCode (rs.flatMap refOf)).length ≤ (recordsCode rs).length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    cases r <;> simp only [List.flatMap_cons,refOf,List.nil_append,List.singleton_append,
      listCode_length_cons,recordsCode] at ih ⊢
    all_goals try omega
    simp only [Typed.record,Typed.recordFields,sumCode,List.length_cons]
    change 2*(refCode _).length+2+_ ≤ 2*((refCode _).length+1+1+1)+2+_
    omega

private theorem weight_length (b : BoxBlock) : (b.copies*b.factors.length).bits.length ≤ (blockCode b).length := by
  have h := bits_length_mul b.copies b.factors.length
  have hs : b.factors.length.bits.length ≤ b.factors.length := by
    rw [Nat.size_eq_bits_len]; exact Nat.size_le.mpr Nat.lt_two_pow_self
  have hl := list_length_le_code Typed.factor b.factors
  simp only [blockCode,prodCode,pairBits_length]
  omega

private theorem weights_le (bs : List BoxBlock) :
    (Typed.naturals (bs.map fun b => b.copies*b.factors.length)).length ≤ (listCode blockCode bs).length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have := weight_length b
    simp only [Typed.naturals,List.map_cons,listCode_length_cons] at ih ⊢
    omega

/-- Every actual compact lookup is bounded by degree thirty in the original and resolved
word lengths. This includes repeated references to one private box. -/
theorem measured_getBlocks : Procedure.Measured blockSpan 30 getBlocks id := by
  unfold getBlocks
  rw [Procedure.Measured.congrFun]
  apply Procedure.Measured.comp
  · apply Procedure.Measured.pair
    · exact Procedure.Measured.of_degree _ 30 (by decide) _ _ (by cqf_degree) (H := 1)
        (by simp [blockSpan])
    · exact Procedure.Measured.of_degree _ 30 (by decide) _ _ (by cqf_degree) (H := 1)
        (by simp [blockSpan])
  · apply Procedure.Measured.enlarge (e:=30) (d:=10) _ (by decide)
    apply Procedure.measured_listMapWith (H:=2) (K:=resolveP.bound.eval 1*2^9)
    · intro D
      have h := refs_le D.records
      change (prodCode boxesCode (listCode refCode) (D.boxes,D.records.flatMap refOf)).length+
          (listCode blockCode ((D.records.flatMap refOf).map (resolve D.boxes))).length+1 ≤ _
      rw [blocks_eq]
      simp only [Typed.directory,blockSpan,prodCode,pairBits_length,recordsCode,boxesCode] at h ⊢
      omega
    · intro D b hb
      change b ∈ D.records.flatMap refOf at hb
      have h := code_le_of_mem refCode hb
      have hr := refs_le D.records
      have hlen : (prodCode boxesCode refCode (D.boxes,b)).length+1 ≤ 2*(blockSpan D+1) := by
        simp only [blockSpan,Typed.directory,prodCode,pairBits_length,boxesCode,recordsCode] at hr ⊢
        simp only [refCode,prodCode,pairBits_length] at h hr
        omega
      have hc := resolveP.cost_pow (D.boxes,b) (d:=9) (by cqf_degree)
      exact hc.trans (by simpa only [Nat.mul_pow,Nat.mul_assoc] using
        Nat.mul_le_mul_left (resolveP.bound.eval 1) (Nat.pow_le_pow_left hlen 9))

private theorem measured_oneWeight :
    Procedure.Measured (fun x => (prodCode emptyCode blockCode x).length) 9 oneWeight id := by
  unfold oneWeight
  apply Procedure.Measured.comp
  · exact Procedure.Measured.of_degree _ 9 (by decide) _ _ (by cqf_degree) (H := 1) (by simp)
  · apply Procedure.Measured.reparam measured_blockMultiplicity _ (H:=1)
    intro x
    simp only [prodCode,pairBits_length,id_eq,Nat.one_mul]
    omega

private theorem measured_weights : Procedure.Measured blockSpan 30 weights id := by
  unfold weights
  apply Procedure.Measured.comp
  · apply Procedure.Measured.pair
    · exact Procedure.Measured.of_degree _ 30 (by decide) _ _ (by cqf_degree) (H:=1)
        (by simp [blockSpan])
    · exact measured_getBlocks
  · obtain ⟨K,hK⟩ := measured_oneWeight
    apply Procedure.Measured.enlarge (e:=30) (d:=10) _ (by decide)
    apply Procedure.measured_listMapWith (H:=3) (K:=K*2^9)
    · intro D
      have h := weights_le D.blocks
      change (prodCode emptyCode (listCode blockCode) ((),D.blocks)).length+
          (Typed.naturals (D.blocks.map fun b => b.copies*b.factors.length)).length+1 ≤ _
      simp only [blockSpan,prodCode,pairBits_length,emptyCode,List.length_nil]
      omega
    · intro D b hb
      change b ∈ D.blocks at hb
      have := code_le_of_mem blockCode hb
      have hsize : (prodCode emptyCode blockCode ((),b)).length+1 ≤ 2*(blockSpan D+1) := by
        simp only [blockSpan,prodCode,pairBits_length,emptyCode,List.length_nil]
        omega
      exact ((Procedure.cost_le_meter oneWeight ((),b)).trans (hK ((),b))).trans (by
        simpa only [Nat.mul_pow,Nat.mul_assoc] using Nat.mul_le_mul_left K (Nat.pow_le_pow_left hsize 9))

/-- The actual binary subtotal computation has a uniform operational bound, including
its compact source resolution and the computation of every original multiplicity. -/
theorem measured_getVisitCount : Procedure.Measured blockSpan 30 getVisitCount id := by
  unfold getVisitCount
  apply Procedure.Measured.comp _ _ _ measured_weights
  apply Procedure.Measured.enlarge (d:=9) _ (by decide)
  apply Procedure.Measured.reparam measured_sumBinary _ (H:=1)
  intro D
  have := weights_le D.blocks
  simp only [blockSpan,id_eq,Nat.one_mul]
  omega

/-- Prefix computations are charged on the actual resolved directory and binary index,
even if the requested index is beyond the number of physical descriptors. -/
theorem measured_getBlockStart : Procedure.Measured (fun x => blockSpan x.1 + x.2.bits.length)
    30 getBlockStart id := by
  let s := fun x : Directory × ℕ => blockSpan x.1 + x.2.bits.length
  let d := Procedure.first Typed.directory Nat.bits
  let i := Procedure.second Typed.directory Nat.bits
  let w := weights.comp d
  have hd : Procedure.Measured s 30 d id := Procedure.Measured.of_degree _ _ (by decide)
    _ _ (by cqf_degree) (H:=3) (by intro x; simp only [s,blockSpan,id_eq,prodCode,pairBits_length]; omega)
  have hi : Procedure.Measured s 30 i id := Procedure.Measured.of_degree _ _ (by decide)
    _ _ (by cqf_degree) (H:=3) (by intro x; simp only [s,blockSpan,id_eq,prodCode,pairBits_length]; omega)
  have hw : Procedure.Measured s 30 w id := by
    apply Procedure.Measured.comp _ _ _ hd
    exact Procedure.Measured.reparam measured_weights _ (H:=1) (by simp [s])
  have hk : Procedure.Measured s 30 (takeWeights.comp (w.pair i)) id := by
    apply Procedure.Measured.comp _ _ _ (Procedure.Measured.pair _ _ _ hw hi)
    apply Procedure.Measured.enlarge (d:=9) _ (by decide)
    apply Procedure.Measured.reparam measured_takeWeights _ (H:=3)
    intro x
    have := weights_le x.1.blocks
    simp only [s,blockSpan,prodCode,pairBits_length,id_eq,Function.comp_apply]
    omega
  unfold getBlockStart
  rw [Procedure.Measured.congrFun]
  apply Procedure.Measured.comp _ _ _ hk
  apply Procedure.Measured.enlarge (d:=9) _ (by decide)
  apply Procedure.Measured.reparam measured_sumBinary _ (H:=1)
  intro x
  have h := listCode_length_take_le Nat.bits x.2 (x.1.blocks.map fun b => b.copies*b.factors.length)
  have h' := weights_le x.1.blocks
  simp only [s,blockSpan,id_eq,Function.comp_apply,Nat.one_mul,Typed.naturals] at h' ⊢
  omega

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellTypedBlockSize.lean
section

/-! # Bit length of the resolved one-copy block directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

/-- Field widths of resolved references are inherited from the original public records
and the actual referenced private tables. A missing private table has no factors. -/
theorem resolved_fields (D : Directory) {p U : ℕ} (h : RawFields D p U) (b : BoxBlock)
    (hb : b ∈ D.blocks) : b.base ≤ U ∧ b.copies ≤ U ∧ b.stride ≤ U ∧
      ∀ f ∈ b.factors, FactorFields f U := by
  obtain ⟨r,hr,he⟩ := List.mem_filterMap.mp hb
  cases r with
  | zero | equal | profile => contradiction
  | box id base c stride =>
    change some (⟨base,c,stride,D.boxes.getD id []⟩ : BoxBlock) = some b at he
    obtain rfl := Option.some.inj he
    obtain ⟨_,_,hbase,hc,hs⟩ := h.records (.box id base c stride) hr
    refine ⟨hbase,hc,hs,?_⟩
    intro f hf
    by_cases hi : id < D.boxes.length
    · exact (h.boxes D.boxes[id] (List.getElem_mem hi)).2 f
        (by simpa only [List.getD,List.getElem?_eq_getElem hi,Option.getD_some] using hf)
    · simp only [List.getD,List.getElem?_eq_none (Nat.le_of_not_gt hi),Option.getD_none,List.not_mem_nil] at hf

private def factorMass (fs : List Factor) := (fs.map fun f => 10000*f.staticMass).sum

private theorem factor_list_length (fs : List Factor) {U : ℕ}
    (h : ∀ f ∈ fs, FactorFields f U) :
    (listCode Typed.factor fs).length ≤ 2*(fs.length+factorMass fs)*(U.size+1)+1 := by
  induction fs with
  | nil => simp [listCode,factorMass]
  | cons f fs ih =>
    have hx := typed_factor_length_of_mass f (h f List.mem_cons_self)
    have hi := ih (fun x hx => h x (.tail _ hx))
    simp only [factorMass,List.map_cons,List.sum_cons,List.length_cons,listCode_length_cons] at hi ⊢
    nlinarith only [hx,hi,Nat.zero_le (f.staticMass*(U.size+1)),Nat.zero_le U.size]

private theorem block_entry_length (b : BoxBlock) {U : ℕ}
    (h : b.base ≤ U ∧ b.copies ≤ U ∧ b.stride ≤ U ∧ ∀ f ∈ b.factors, FactorFields f U) :
    2*(blockCode b).length+2 ≤
      8*(4+b.factors.length+factorMass b.factors)*(U.size+1) := by
  have hl := factor_list_length b.factors h.2.2.2
  have hb := Nat.size_le_size h.1
  have hc := Nat.size_le_size h.2.1
  have hs := Nat.size_le_size h.2.2.1
  simp only [blockCode,prodCode,pairBits_length,Nat.size_eq_bits_len]
  nlinarith only [hl,hb,hc,hs,Nat.zero_le (b.factors.length*(U.size+1)),
    Nat.zero_le (factorMass b.factors*(U.size+1)),Nat.zero_le U.size]

/-- Resolving repeated private references increases stored data only according to the
actual one-copy sweep mass and the widths of the original scalar fields. -/
theorem resolved_length_le (D : Directory) {p U : ℕ} (h : RawFields D p U) :
    (listCode blockCode D.blocks).length ≤ 8*D.boxMass*(U.size+1) := by
  have gen (bs : List BoxBlock) (hh : ∀ b ∈ bs, b ∈ D.blocks) :
      (listCode blockCode bs).length ≤
        8*((bs.map fun b => 4+b.factors.length+factorMass b.factors).sum+1)*(U.size+1) := by
    induction bs with
    | nil => simp [listCode]; omega
    | cons b bs ih =>
      have hi := ih (fun z hz => hh z (.tail _ hz))
      have hx := block_entry_length b (resolved_fields D h b (hh b List.mem_cons_self))
      simp only [listCode_length_cons,List.map_cons,List.sum_cons]
      nlinarith only [hi,hx]
  exact gen D.blocks (fun _ hx => hx)

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellBoxSpanStatic.lean
section

/-! # Static bound for source and resolved box words

Resolving a reference may repeat a one-copy table. Its output length is charged
to the directory's resolved box mass. Together with the complete typed input
this controls the actual cost of reference resolution and the visit counter.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

/-- Static size of the source and resolved one-copy block tables combined. -/
theorem blockSpan_static_le (D : Directory) (p : ℕ) {A M U B j n : ℕ}
    (hs : D.StaticBounds A M) (hstore : storedMass D ≤ A*(M+1)^2) (hraw : RawFields D p U)
    (hu : U ≤ B*(n+2)^j) :
    blockSpan D ≤ (300*(8*A+4)+8*A)*(B.size+j+1)*(M+1)^2*(n.size+1) := by
  have hs₁ := typed_directory_length_static D p hs hstore hraw hu
  have hs₂ := resolved_length_le D hraw
  have hb := CellMacro.Generator.size_of_polynomial_field hu
  have hwidth : U.size+1 ≤ (B.size+j+1)*(n.size+1) := by
    rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
    have := Nat.le_mul_of_pos_right B.size (by omega : 0 < n.size+1)
    omega
  have hm : M+1 ≤ (M+1)^2 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ M+1) (by decide : 1 ≤ 2)
  have hbox := hs.boxes.trans (Nat.mul_le_mul_left A hm)
  unfold blockSpan
  calc _ ≤ 300*(8*A+4)*(B.size+j+1)*(M+1)^2*(n.size+1)+8*D.boxMass*(U.size+1) :=
           Nat.add_le_add hs₁ hs₂
       _ ≤ 300*(8*A+4)*(B.size+j+1)*(M+1)^2*(n.size+1)+8*(A*(M+1)^2)*((B.size+j+1)*(n.size+1)) :=
           Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left 8 hbox) hwidth) _
       _ = _ := by ring

/-- A fixed clock of degree `d` on the actual combined table lengths incurs degree
`2*d` in the local load and degree `d` in the global binary width. -/
theorem meter_static_of_blockSpan {β : Type} {eb : β → List Bool} {f : Directory → β}
    {d : ℕ} {prog : Procedure Typed.directory eb f} (hp : Procedure.Measured blockSpan d prog id)
    (A B j : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ (D : Directory) (p M U n : ℕ),
      D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D p U → U ≤ B*(n+2)^j →
      prog.meter D ≤ C*(M+1)^(2*d)*(n.size+1)^d := by
  obtain ⟨K,hK⟩ := hp
  let T := (300*(8*A+4)+8*A)*(B.size+j+1)
  refine ⟨(K+1)*(T+1)^d,by positivity,?_⟩
  intro D p M U n hs hstore hraw hu
  have hb := blockSpan_static_le D p hs hstore hraw hu
  let L := (M+1)^2*(n.size+1)
  have hL : 0 < L := by dsimp [L]; positivity
  have hspan : blockSpan D+1 ≤ (T+1)*L := by
    change blockSpan D ≤ T*(M+1)^2*(n.size+1) at hb
    rw [Nat.mul_assoc] at hb
    change blockSpan D ≤ T*L at hb
    rw [Nat.add_mul,Nat.one_mul]
    omega
  calc prog.meter D ≤ K*(blockSpan D+1)^d := hK D
       _ ≤ (K+1)*((T+1)*L)^d := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hspan d)
       _ = (K+1)*(T+1)^d*(M+1)^(2*d)*(n.size+1)^d := by
          simp only [L,Nat.mul_pow,← pow_mul,Nat.mul_assoc]

/-- Clock for the physical visit-count subroutine, with one coefficient valid for all
directories, private-wire counts and local loads at these fixed scale parameters. -/
theorem getVisitCount_meter_static (A B j : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ (D : Directory) (p M U n : ℕ),
      D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D p U → U ≤ B*(n+2)^j →
      getVisitCount.meter D ≤ C*(M+1)^60*(n.size+1)^30 :=
  meter_static_of_blockSpan measured_getVisitCount A B j

/-- The physical reference-resolution procedure has the same clock exponents. -/
theorem getBlocks_meter_static (A B j : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ (D : Directory) (p M U n : ℕ),
      D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D p U → U ≤ B*(n+2)^j →
      getBlocks.meter D ≤ C*(M+1)^60*(n.size+1)^30 :=
  meter_static_of_blockSpan measured_getBlocks A B j

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellBoxSpanWidth.lean
section

/-! # Combined private box span for arbitrary binary identifier widths

Global record IDs may be numerically large. Their contribution to the
source and resolved block tables is through their canonical binary length.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

/-- The raw numerical maximum enters the block-span estimate only through its binary width. -/
theorem blockSpan_static_width (D : Directory) (p : ℕ) {A M U : ℕ} (hs : D.StaticBounds A M)
    (hstore : storedMass D ≤ A*(M+1)^2) (h : RawFields D p U) :
    blockSpan D ≤ (300*(8*A+4)+8*A)*(M+1)^2*(U.size+1) := by
  have hw := words_length_from_static D p hs hstore
  have hd := (typed_directory_length D p h).trans
    (Nat.mul_le_mul_right (U.size+1) (Nat.mul_le_mul_left 300 hw))
  have hm : M+1 ≤ (M+1)^2 := Nat.le_self_pow (by decide) _
  have hb := (resolved_length_le D h).trans
    (Nat.mul_le_mul_right (U.size+1) (Nat.mul_le_mul_left 8 (hs.boxes.trans (Nat.mul_le_mul_left A hm))))
  exact (Nat.add_le_add hd hb).trans_eq (by ring)

/-- An actual degree-`d` clock on box span gives degree `2*d` in local load and
degree `j*d` in any global width scale controlling the scalar fields. -/
theorem meter_width_of_blockSpan {β : Type} {eb : β → List Bool} {f : Directory → β}
    {d : ℕ} {prog : Procedure Typed.directory eb f} (hp : Procedure.Measured blockSpan d prog id)
    (A B j : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ (D : Directory) (p M U L : ℕ), 0 < L →
      D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D p U → U.size+1 ≤ B*L^j →
      prog.meter D ≤ C*(M+1)^(2*d)*L^(j*d) := by
  obtain ⟨K,hK⟩ := hp
  let H := (300*(8*A+4)+8*A)*B
  refine ⟨(K+1)*(H+1)^d,by positivity,?_⟩
  intro D p M U L hL hs hstore h hu
  have hb := (blockSpan_static_width D p hs hstore h).trans (Nat.mul_le_mul_left _ hu)
  let S := (M+1)^2*L^j
  have hS : 0 < S := by dsimp [S]; positivity
  have hspan : blockSpan D+1 ≤ (H+1)*S := by
    have : (300*(8*A+4)+8*A)*(M+1)^2*(B*L^j) = H*S := by dsimp [H,S]; ring
    rw [this] at hb
    rw [Nat.add_mul,Nat.one_mul]; omega
  calc prog.meter D ≤ K*(blockSpan D+1)^d := hK D
       _ ≤ (K+1)*((H+1)*S)^d := Nat.mul_le_mul (Nat.le_succ K) (Nat.pow_le_pow_left hspan d)
       _ = _ := by simp only [S,Nat.mul_pow,← pow_mul,Nat.mul_assoc]

/-- The visit counter works with every width scale that bounds the stored binary IDs. -/
theorem getVisitCount_meter_static_width (A B j : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ (D : Directory) (p M U L : ℕ), 0 < L →
      D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D p U → U.size+1 ≤ B*L^j →
      getVisitCount.meter D ≤ C*(M+1)^60*L^(j*30) :=
  meter_width_of_blockSpan measured_getVisitCount A B j

/-- The resolved-block routine has the same uniform bit-width guarantee. -/
theorem getBlocks_meter_static_width (A B j : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ (D : Directory) (p M U L : ℕ), 0 < L →
      D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D p U → U.size+1 ≤ B*L^j →
      getBlocks.meter D ≤ C*(M+1)^60*L^(j*30) :=
  meter_width_of_blockSpan measured_getBlocks A B j

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end
