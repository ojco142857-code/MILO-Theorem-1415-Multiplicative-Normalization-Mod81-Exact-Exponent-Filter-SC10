import Teorema1415NormalizaSC10Mod81

/-!
# Teorema #1415 de MILO (`normaliza`) — Módulo Verificado con Motores Estructurales

Certifica de forma autocontenida en Lean 4.36.0 + Mathlib el Teorema #1415 (`normaliza`,
Sección 8.113) junto con cuatro motores estructurales y el Teorema Maestro:

1. Motor 1 (`orden_exacto_cuatro_y_logaritmos_81_1415`): orden multiplicativo exacto `27` de
   `4 ∈ (ZMod 81)ˣ` (`4^27 = 1`, `4^9 ≠ 1`, `4^3 ≠ 1`) y logaritmos discretos exactos
   `13 = 4^4`, `17^2 = 4^6`, `181^4 = 4^15` y `181^4 * (4^6)^2 = 1` en `ZMod 81`.
2. Motor 2 (`filtro_exponente_mod27_y_obstruccion_mod3_1415`): clasificación exacta de los
   27 exponentes en `ZMod 81` (`j ∈ {0, 3, 12, 21}`) y consecuencia aritmética universal
   `3 ∣ h` para toda solución entera de `x² + 181^(4c) = 13^h * 17^(2b)`.
3. Motor 3 (`optimalidad_cuatro_clases_y_salto_mod27_mod81_1415`): realizabilidad explícita
   de las cuatro clases admisibles (`y = 0, 12, 3, 6` para `j = 0, 3, 12, 21`) y separación
   estricta entre módulo `27` (6 clases admisibles, incluyendo `j = 9, 18`) y módulo `81`
   (que excluye `j = 9` y `j = 18`).
4. Motor 4 (`necesidad_hipotesis_y_testigo_negativo_1415`): necesidad de la hipótesis `eqn`
   (para `(h, b, c) = (1, 0, 0)`, `j = 4` no admite ningún `y : ZMod 81` con `y² + 1 = 4^4`,
   luego no existe `x : ℤ` con `x² + 1 = 13`).
5. Teorema Maestro (`teorema_1415_maestro_normaliza_SC10_mod81`): unifica el Teorema #1415
   y los cuatro motores estructurales.
-/

namespace MILO.SC10Cruce81

/-- Motor 1: Orden multiplicativo exacto `27` de `4 ∈ (ZMod 81)ˣ` y logaritmos discretos
    exactos de `13`, `17²` y `181⁴` en base `4` módulo `81`. -/
theorem orden_exacto_cuatro_y_logaritmos_81_1415 :
    ((4 : ZMod 81) ^ 27 = 1 ∧ (4 : ZMod 81) ^ 9 ≠ 1 ∧ (4 : ZMod 81) ^ 3 ≠ 1) ∧
    ((13 : ZMod 81) = 4 ^ 4 ∧ (17 : ZMod 81) ^ 2 = 4 ^ 6 ∧
     (181 : ZMod 81) ^ 4 = 4 ^ 15 ∧ (181 : ZMod 81) ^ 4 * ((4 : ZMod 81) ^ 6) ^ 2 = 1) := by
  decide

/-- Motor 2: Desde `normaliza`, el exponente `j = (4*h + 6*b + 12*c) % 27` solo puede tomar
    los cuatro valores `{0, 3, 12, 21}` (excluyendo 23/27 clases), lo que fuerza `3 ∣ h`. -/
theorem filtro_exponente_mod27_y_obstruccion_mod3_1415 (x : ℤ) (h b c : ℕ)
    (eqn : x ^ 2 + 181 ^ (4 * c) = (13 : ℤ) ^ h * 17 ^ (2 * b)) :
    let j := (4 * h + 6 * b + 12 * c) % 27
    (j = 0 ∨ j = 3 ∨ j = 12 ∨ j = 21) ∧ h % 3 = 0 := by
  obtain ⟨y, hy⟩ := normaliza x h b c eqn
  let j : Fin 27 := ⟨(4 * h + 6 * b + 12 * c) % 27, by omega⟩
  have tab : ∀ (k : Fin 27) (z : ZMod 81), z ^ 2 + 1 = 4 ^ k.val →
      k.val = 0 ∨ k.val = 3 ∨ k.val = 12 ∨ k.val = 21 := by
    set_option maxRecDepth 10000 in decide
  have hj := tab j y hy
  refine ⟨hj, ?_⟩
  change (4 * h + 6 * b + 12 * c) % 27 = 0 ∨ (4 * h + 6 * b + 12 * c) % 27 = 3 ∨
         (4 * h + 6 * b + 12 * c) % 27 = 12 ∨ (4 * h + 6 * b + 12 * c) % 27 = 21 at hj
  omega

/-- Motor 3: Optimalidad de las cuatro clases admisibles `{0, 3, 12, 21}` (testigos explícitos
    `y = 0, 12, 3, 6` en `ZMod 81`) y salto estricto de `ZMod 27` a `ZMod 81` (`j = 9, 18`
    tienen solución módulo `27` pero ninguna solución módulo `81`). -/
theorem optimalidad_cuatro_clases_y_salto_mod27_mod81_1415 :
    ((0 : ZMod 81) ^ 2 + 1 = 4 ^ 0 ∧
     (12 : ZMod 81) ^ 2 + 1 = 4 ^ 3 ∧
     (3 : ZMod 81) ^ 2 + 1 = 4 ^ 12 ∧
     (6 : ZMod 81) ^ 2 + 1 = 4 ^ 21) ∧
    ((0 : ZMod 27) ^ 2 + 1 = 4 ^ 9 ∧ (0 : ZMod 27) ^ 2 + 1 = 4 ^ 18) ∧
    (∀ y : ZMod 81, y ^ 2 + 1 ≠ 4 ^ 9) ∧
    (∀ y : ZMod 81, y ^ 2 + 1 ≠ 4 ^ 18) := by
  decide

/-- Motor 4: Necesidad de la hipótesis `eqn` y testigo negativo explícito: para `(h, b, c) = (1, 0, 0)`,
    no existe `y : ZMod 81` con `y² + 1 = 4^4` ni entero `x : ℤ` con `x² + 181^0 = 13^1 * 17^0`. -/
theorem necesidad_hipotesis_y_testigo_negativo_1415 :
    (∀ y : ZMod 81, y ^ 2 + 1 ≠ 4 ^ 4) ∧
    (∀ x : ℤ, x ^ 2 + 181 ^ (4 * 0) ≠ (13 : ℤ) ^ 1 * 17 ^ (2 * 0)) := by
  refine ⟨by decide, ?_⟩
  intro x hx
  have h := filtro_exponente_mod27_y_obstruccion_mod3_1415 x 1 0 0 hx
  omega

/-- Teorema Maestro del Teorema #1415 (`normaliza`): unifica la normalización en `ZMod 81`,
    el orden exacto `27` de `4`, el filtro de cuatro clases con obstrucción `3 ∣ h`,
    la optimalidad con salto `mod 27 → mod 81` y la exclusión de `(1, 0, 0)`. -/
theorem teorema_1415_maestro_normaliza_SC10_mod81 (x : ℤ) (h b c : ℕ)
    (eqn : x ^ 2 + 181 ^ (4 * c) = (13 : ℤ) ^ h * 17 ^ (2 * b)) :
    (∃ y : ZMod 81, y ^ 2 + 1 = 4 ^ ((4 * h + 6 * b + 12 * c) % 27)) ∧
    (((4 * h + 6 * b + 12 * c) % 27 = 0 ∨ (4 * h + 6 * b + 12 * c) % 27 = 3 ∨
      (4 * h + 6 * b + 12 * c) % 27 = 12 ∨ (4 * h + 6 * b + 12 * c) % 27 = 21) ∧
     h % 3 = 0) ∧
    ((4 : ZMod 81) ^ 27 = 1 ∧ (181 : ZMod 81) ^ 4 * ((4 : ZMod 81) ^ 6) ^ 2 = 1) ∧
    ((∀ y : ZMod 81, y ^ 2 + 1 ≠ 4 ^ 9) ∧ (∀ y : ZMod 81, y ^ 2 + 1 ≠ 4 ^ 18)) := by
  have h0 := normaliza x h b c eqn
  have h1 := orden_exacto_cuatro_y_logaritmos_81_1415
  have h2 := filtro_exponente_mod27_y_obstruccion_mod3_1415 x h b c eqn
  have h3 := optimalidad_cuatro_clases_y_salto_mod27_mod81_1415
  exact ⟨h0, h2, ⟨h1.1.1, h1.2.2.2.2⟩, ⟨h3.2.2.1, h3.2.2.2⟩⟩

#print axioms normaliza
#print axioms orden_exacto_cuatro_y_logaritmos_81_1415
#print axioms filtro_exponente_mod27_y_obstruccion_mod3_1415
#print axioms optimalidad_cuatro_clases_y_salto_mod27_mod81_1415
#print axioms necesidad_hipotesis_y_testigo_negativo_1415
#print axioms teorema_1415_maestro_normaliza_SC10_mod81

end MILO.SC10Cruce81
