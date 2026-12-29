import Mathlib.Data.ZMod.Basic
import Lean.Elab.Tactic.Omega

/-!
# Teorema #1415 del Índice Maestro de MILO — Extracto puro (`normaliza`)

Fuente exacta en el proyecto MILO:
`FORMAL_N3/SC10Cruce81_8_113.lean`, líneas 1–32 (Sección 8.113, `MILO.SC10Cruce81.normaliza`).

Certifica la normalización unitaria en `ZMod 81` de la ecuación diofántica de la rama `SC10`
(`x² + 181^(4c) = 13^h * 17^(2b)`), reduciendo los tres exponentes `(h, b, c)` al único
exponente modular `(4*h + 6*b + 12*c) % 27` en base `4 ∈ (ZMod 81)ˣ`.
-/

namespace MILO.SC10Cruce81

private theorem periodo {R : Type*} [Monoid R] (u : R) (n m : ℕ) (hm : u ^ m = 1) :
    u ^ n = u ^ (n % m) := by
  calc
    u ^ n = u ^ (m * (n / m) + n % m) := congrArg (u ^ ·) (by have := Nat.mod_add_div n m; omega)
    _ = _ := by rw [pow_add, pow_mul, hm, one_pow, one_mul]

/-- **Teorema #1415 del Índice Maestro de MILO (`normaliza`):**
Toda solución entera `(x, h, b, c)` de `x² + 181^(4c) = 13^h * 17^(2b)` proyecta en `ZMod 81`
a un elemento `y = x * (4^6)^c` que satisface `y² + 1 = 4^((4*h + 6*b + 12*c) % 27)`. -/
theorem normaliza (x : ℤ) (h b c : ℕ)
    (eqn : x ^ 2 + 181 ^ (4 * c) = (13 : ℤ) ^ h * 17 ^ (2 * b)) :
    ∃ y : ZMod 81, y ^ 2 + 1 = 4 ^ ((4 * h + 6 * b + 12 * c) % 27) := by
  have H := congrArg (Int.castRingHom (ZMod 81)) eqn
  simp only [map_add, map_mul, map_pow, Int.coe_castRingHom] at H
  change (x : ZMod 81) ^ 2 + (181 : ZMod 81) ^ (4 * c) = (13 : ZMod 81) ^ h * 17 ^ (2 * b) at H
  let w : ZMod 81 := 4 ^ 6
  have hi : (181 : ZMod 81) ^ (4 * c) * (w ^ c) ^ 2 = 1 := by
    rw [pow_mul (181 : ZMod 81), ← pow_mul w c 2, Nat.mul_comm c 2, pow_mul w 2 c, ← mul_pow]
    have hw : (181 : ZMod 81) ^ 4 * w ^ 2 = 1 := by decide
    rw [hw, one_pow]
  refine ⟨(x : ZMod 81) * w ^ c, ?_⟩
  calc
    _ = ((x : ZMod 81) ^ 2 + 181 ^ (4 * c)) * (w ^ c) ^ 2 := by rw [add_mul, hi, mul_pow]
    _ = (13 : ZMod 81) ^ h * 17 ^ (2 * b) * (w ^ c) ^ 2 := by rw [H]
    _ = (4 : ZMod 81) ^ (4 * h + 6 * b + 12 * c) := by
      rw [show (13 : ZMod 81) = 4 ^ 4 by decide, pow_mul (17 : ZMod 81),
          show (17 : ZMod 81) ^ 2 = 4 ^ 6 by decide]
      dsimp [w]
      simp only [← pow_mul, ← pow_add]
      congr 1 <;> omega
    _ = _ := periodo _ _ _ (by decide)

#print axioms normaliza

end MILO.SC10Cruce81
