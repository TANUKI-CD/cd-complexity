module

public import OctonionRank.Zorn

@[expose] public section

/-! Coefficient tables from D20_Qi_family.json in octonion-rank-certificates.
SHA-256 6879556d57ae0afeb3ceae2562adc4f5c69c8525ea192123d9eb15ac6d6a3d6b. See generate_tables.py. -/

namespace OctonionRank.Sharpness

variable {F : Type*} [Field F]

def weightA : Fin 8 → ℕ := ![1, 3, 2, 0, 3, 0, 2, 1]

def repA (ι h b : F) : Fin 4 → Vec 8 F := ![
  ![h, h, 0, 0, -8*ι, -b, -ι, -8*ι],
  ![ι*h*b^2, -ι*h*b^2, -16*ι*h, -16*h*b, 8*b^2, -b^2, ι*b, -8*b^2],
  ![ι*h*b, -ι*h*b, -16*ι, 16*b, 8*b, 0, 0, -8*b],
  ![h*b^2, h*b^2, -16*ι, -16*b, -8*ι*b^2, h*b^2, -ι*h*b, -8*ι*b^2]]

def monoA (F : Type*) [Field F] : Fin 4 → Vec 8 F := ![
  ![1, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 1],
  ![0, 1, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 1, 0, 0, 0]]

def weightB : Fin 8 → ℕ := ![2, 2, 1, 3, 0, 1, 3, 0]

def repB (ι h b : F) : Fin 4 → Vec 8 F := ![
  ![-16*h, b, 8*ι, 8*b, -16*h, ι*h*b, h, b],
  ![0, ι*b^2, -8*ι, 8*b, 0, ι*h*b, -h, -ι*b^2],
  ![-16*ι, -ι*h*b, 8*ι, 8*b, 16*ι, ι*h*b, h, ι*h*b],
  ![16*b, 0, -8*ι, 8*b, 16*b, ι*h*b, -h, 0]]

def monoB (F : Type*) [Field F] : Fin 4 → Vec 8 F := ![
  ![0, 0, 1, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 1, 0],
  ![0, 0, 0, 1, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 1, 0, 0]]

def weightC : Fin 8 → ℕ := ![1, 1, 2, 0, 3, 2, 0, 3]

def repC (ι h b : F) : Fin 4 → Vec 8 F := ![
  ![0, 128*b^3, 8*ι*b^4, 8*b^3, 0, 8*b^3, -8*ι*b^4, 16*ι*h*b^3],
  ![8*h*b, -128, -8*b^2, -8*ι*b, ι*h^2*b, 8*ι*b, -8*b^2, -16*ι*h],
  ![8*b^3, 0, 8*b^3, -8*ι*b^2, ι*h*b^3, 8*ι*b^2, 8*b^3, 0],
  ![8*b, 128*h, -8*ι*b^2, 8*b, ι*h*b, 8*b, 8*ι*b^2, 16*ι*h^2]]

def monoC (F : Type*) [Field F] : Fin 4 → Vec 8 F := ![
  ![0, 0, 2, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 2, 0],
  ![0, 0, 0, 0, 0, -2, 0, 0],
  ![0, 0, 0, -2, 0, 0, 0, 0]]

end OctonionRank.Sharpness
