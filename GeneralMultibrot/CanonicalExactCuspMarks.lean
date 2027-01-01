/-
Private general-degree Multibrot. Actual q ray-access marks at one
q-petal cusp exhaust EVERY intrinsic mark attainable by a simple
physical approach.  This is the finite-exhaustion half of AL4.1 and
the cusp-exception assertion of AL4.3, not a schematic count.
-/
module
public import GeneralMultibrot.CanonicalArbitraryCuspAccessCount

@[expose] public section
open Set Filter Topology Metric Function Complex
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum

/-- Bundle the actual positive-time simple physical access data,
with exact known circular limit (not a chosen abstract prime end). -/
structure ActualSimpleAccess (K : Set ℂ) (θ : ℂ→ℂ) (p : ℂ) where
  f : ℝ→ℂ
  cont : Continuous f
  zero : f 0=p
  out : ∀ t∈Ioc 0 1,f t∈Kᶜ
  inj : InjOn f (Icc 0 1)
  phase : ℂ
  unit : ‖phase‖=1
  limit : Tendsto (θ∘f) (𝓝[>] (0:ℝ)) (𝓝 phase)

/-- Exactly the actual q distinct ordinary ray marks are possible at
a q-petal cusp. An additional attainable mark would supply q+1
genuinely different simple physical access directions. -/
theorem actual_cusp_marks_exhaust {K : Set ℂ} {φ θ : ℂ→ℂ}
    (E : ExteriorPair K φ θ) (hK : IsCompact K) {p : ℂ} (hp : p∈K)
    {q : ℕ} (hq : 0<q)
    (Q : Fin q→Set ℂ) (hQ : ∀ j,IsPreconnected (Q j))
    (hCover : ⋃ j,Q j=K\{p})
    (A : Fin q→ActualSimpleAccess K θ p) (hA : Injective fun j=>(A j).phase)
    (B : ActualSimpleAccess K θ p) :
    ∃ j : Fin q,B.phase=(A j).phase := by
  by_contra! hne
  let C : Fin (q+1)→ActualSimpleAccess K θ p := Fin.lastCases B A
  have hC : Injective fun j=>(C j).phase := by
    intro i j
    induction i using Fin.lastCases <;> induction j using Fin.lastCases
    · intro _
      rfl
    · intro he
      exact False.elim (hne _ (by simpa [C] using he))
    · intro he
      exact False.elim (hne _ (by simpa [C] using he.symm))
    · intro he
      have h := hA (by simpa [C] using he)
      exact congrArg Fin.castSucc h
  have hcount := actual_arbitrary_cusp_access_count E hK hp (m:=q+1) (q:=q) (by omega)
    (fun i=>(C i).f) (fun i=>(C i).cont) (fun i=>(C i).zero)
    (fun i=>(C i).out) (fun i=>(C i).inj) (fun i=>(C i).phase)
    hC (fun i=>(C i).unit) (fun i=>(C i).limit) Q hQ hCover
  omega

end GeneralMultibrot.CanonicalFullContinuum
