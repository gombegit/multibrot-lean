/-
Actual stationary-cycle normalized inverse branch limits: the
single- and two-branch pointwise mass inequalities follow from
true polynomial pushforward defects with checked orbit overlap.
-/
module
public import GeneralMultibrot.OffOneTwoBranchMass
public import GeneralMultibrot.OffOneForwardOverlap
public import GeneralMultibrot.UnboundedNearNeutralNormalizedChain

@[expose] public section
noncomputable section
open Set Filter Function Topology Metric Complex MeasureTheory
open scoped BigOperators Real
namespace GeneralMultibrot.UnboundedA2
open GeneralMultibrot.Levin UnboundedNearNeutralExtraction UnboundedNearNeutralChain
open UnboundedNearNeutralNormalizedChain
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree)
variable [Deg : CuspDegree]
set_option maxHeartbeats 3000000
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

structure OffOneBlow where
  𝒰 : Ultrafilter ℕ
  le : (𝒰 : Filter ℕ)≤atTop
  c : ℕ→ℂ
  p : ℕ→ℕ
  [ne : ∀ n,NeZero (p n)]
  B : ∀ n,Cycle (c n) (p n)
  two_le : ∀ n,2≤p n
  k : ∀ n,ZMod (p n)
  α : ℕ→ℂ
  γ : ℕ→ℂ
  hα : ∀ n,α n≠0
  hγ : ∀ n,γ n=(B n).b (k n)
  hαk : ∀ n,‖α n‖=(B n).sp (k n)
  hz : ∀ n,ExactPeriodicPoint Deg.d (c n) (γ n) (p n)
  hm0 : ∀ n,cycleMultiplier Deg.d (c n) (γ n) (p n)≠0
  normμ : Tendsto (fun n=>‖cycleMultiplier Deg.d (c n) (γ n) (p n)‖) 𝒰 (𝓝 1)
  A : ∀ n,InvariantCycleData Deg.d (p n) (c n) (γ n)
  E : Set ℂ
  closed : IsClosed E
  disc : IsDiscrete E
  free : ∀ x r,closedBall x r⊆Eᶜ→∀ᶠ n in 𝒰,∀ z∈closedBall x r,
    (∀ i,α n*z+γ n≠(B n).b i) ∧ ∀ j,1≤j→j≤p n→α n*z+γ n≠crit (c n) j
  N : ℕ→ℝ
  one_le : ∀ n,1≤N n
  q : ℂ→ℂ
  mero : ∀ x,MeromorphicAt q x
  diffQ : DifferentiableOn ℂ q Eᶜ
  ne0 : ∃ x∉E,q x≠0
  conv : TendstoLocallyUniformlyOn
    (fun n x=>normalizedDifferential (A n) (α n) 1 x/N n) q 𝒰 Eᶜ

attribute [instance] OffOneBlow.ne
namespace OffOneBlow
variable (S : OffOneBlow)

def qn (n : ℕ) : ℂ→ℂ := normalizedDifferential (S.A n) (S.α n) 1

def mass (n : ℕ) : ℝ := 2*Real.pi*Real.log ‖cycleMultiplier Deg.d (S.c n) (S.γ n) (S.p n)‖

theorem mass_zero : Tendsto S.mass S.𝒰 (𝓝 0) := by
  have hh := (Real.continuousAt_log (by norm_num : (1:ℝ)≠0)).tendsto.comp S.normμ
  change Tendsto (fun n=>2*Real.pi*Real.log ‖cycleMultiplier Deg.d (S.c n) (S.γ n) (S.p n)‖) S.𝒰 (𝓝 0)
  simpa [Function.comp_def] using hh.const_mul (2*Real.pi)

theorem mark_mem (n : ℕ) (u : Fin (S.p n)) :
    ((S.A n).fluxData (S.hz n)).b u = (S.B n).b (S.k n+u.val) := by
  change orbitPoint Deg.d (S.c n) (S.γ n) u=(S.B n).b (S.k n+u.val)
  rw [S.hγ]
  change (f (S.c n))^[u.val] ((S.B n).b (S.k n))=_
  rw [Cycle.iterate_b]

/-- Restrict a checked branch to a smaller open disk. -/
theorem _root_.GeneralMultibrot.UnboundedA2.BD.mono {c : ℂ} {p : ℕ} [NeZero p]
    {B : Cycle c p} {k : ZMod p} {α γ : ℂ} {C : ℝ} {x y : ℂ} {r t : ℝ} {I : ℂ→ℂ}
    (h : BD B k α γ C x r I) (hsub : ball y t⊆ball x r) : BD B k α γ C y t I :=
  ⟨h.diff.mono hsub,fun z hz=>h.right z (hsub hz),fun z hz=>h.size z (hsub hz),
    fun z hz=>h.lower z (hsub hz),fun z hz=>h.upper z (hsub hz)⟩

/-- One actual inverse branch, on a disk free of all limiting marks. -/
theorem one_defect {v : ℂ} {t : ℝ} (ht : 0<t) (hE : closedBall v (2*t)⊆S.Eᶜ)
    {C : ℝ} (I : ℕ→ℂ→ℂ)
    (hI : ∀ᶠ n in S.𝒰,BD (S.B n) (S.k n) (S.α n) (S.γ n) C v (2*t) (I n)) :
    ∃ ν : ℕ,∃ G : ℕ→ℂ→ℝ,∀ᶠ n in S.𝒰,
      IntegrableOn (G n) (ball v t) ∧ ∫ x in ball v t,G n x≤ν*S.mass n ∧
      ∀ x∈ball v t,
        ‖S.qn n x-S.qn n (I n x)*deriv (I n) x^2‖+
          ‖S.qn n (I n x)*deriv (I n) x^2‖-‖S.qn n x‖≤G n x := by
  obtain ⟨ν,hν⟩ := exists_nat_ge ((1+8*C^3/t)^2)
  have hsub : ball v t⊆ball v (2*t) := ball_subset_ball (by linarith)
  let V := ball v t
  have hT : ∀ᶠ n in S.𝒰,∃ G : ℂ→ℝ,IntegrableOn G V ∧ ∫ x in V,G x≤ν*S.mass n ∧
      ∀ x∈V,‖S.qn n x-S.qn n (I n x)*deriv (I n) x^2‖+
          ‖S.qn n (I n x)*deriv (I n) x^2‖-‖S.qn n x‖≤G x := by
    filter_upwards [hI,S.free v (2*t) hE] with n hn hf
    let Φ := fun x=>S.α n*I n x+S.γ n
    have hΦ : EqOn Φ (fun x=>S.γ n+S.α n*I n x) V := fun x hx=>add_comm _ _
    have hF : EqOn (fun x=>orbitPoint Deg.d (S.c n) (Φ x) (S.p n))
      (fun x=>S.γ n+S.α n*id x) V := by
      intro x hx
      change (f (S.c n))^[S.p n] (Φ x)=_
      rw [hn.right x (hsub hx)]
      exact add_comm _ _
    have hInj : InjOn (fun x=>orbitPoint Deg.d (S.c n) (Φ x) (S.p n)) V := by
      intro x hx y hy he
      rw [hF hx,hF hy] at he
      exact mul_left_cancel₀ (S.hα n) (add_left_cancel he)
    have hPole : ∀ x∈V,orbitPoint Deg.d (S.c n) (Φ x) (S.p n)∉range ((S.A n).fluxData (S.hz n)).b := by
      intro x hx he
      obtain ⟨i,hi⟩ := he
      rw [S.mark_mem] at hi
      have heq : orbitPoint Deg.d (S.c n) (Φ x) (S.p n)=S.γ n+S.α n*x := hF hx
      rw [heq] at hi
      exact (hf x (ball_subset_closedBall (hsub hx))).1 _ (by simpa only [add_comm] using hi.symm)
    have hOv := hn.forward_overlap (S.two_le n) (S.hα n) ht ht (by rw [←two_mul])
      (fun z hz i=>(hf z (ball_subset_closedBall hz)).1 i) hν
    obtain ⟨G,hG,hM,hP⟩ := actual_normalized_chain_transfer Deg.hd (S.hz n) (S.hm0 n)
      (S.A n) (s:=S.α n) (ω:=1) (S.hα n) isOpen_ball (hn.diff.mono hsub) differentiableOn_id
      hΦ hF hInj hPole hOv
    exact ⟨G,hG,by simpa [mass] using hM,fun x hx=>by simpa [qn,deriv_id] using hP x hx⟩
  obtain ⟨G,hG⟩ := hT.choice
  exact ⟨ν,G,hG⟩

/-- Two actual inverse branches, with no mass duplication in the
stationary limit. -/
theorem two_defect {v : ℂ} {t : ℝ} (ht : 0<t) (hE : closedBall v (2*t)⊆S.Eᶜ)
    {C₁ C₂ : ℝ} (I₁ I₂ : ℕ→ℂ→ℂ)
    (hI₁ : ∀ᶠ n in S.𝒰,BD (S.B n) (S.k n) (S.α n) (S.γ n) C₁ v (2*t) (I₁ n))
    (hI₂ : ∀ᶠ n in S.𝒰,BD (S.B n) (S.k n) (S.α n) (S.γ n) C₂ v (2*t) (I₂ n)) :
    ∃ ν : ℝ,∃ G : ℕ→ℂ→ℝ,∀ᶠ n in S.𝒰,
      IntegrableOn (G n) (ball v t) ∧ ∫ x in ball v t,G n x≤ν*S.mass n ∧
      ∀ x∈ball v t,0≤G n x ∧ (I₁ n x≠I₂ n x→
        ‖S.qn n (I₁ n x)*deriv (I₁ n) x^2‖+
          ‖S.qn n (I₂ n x)*deriv (I₂ n) x^2‖-‖S.qn n x‖≤G n x) := by
  obtain ⟨ν₁,hν₁⟩ := exists_nat_ge ((1+8*C₁^3/t)^2)
  obtain ⟨ν₂,hν₂⟩ := exists_nat_ge ((1+8*C₂^3/t)^2)
  let ν : ℝ := 3*ν₁+ν₂
  have hsub : ball v t⊆ball v (2*t) := ball_subset_ball (by linarith)
  let V := ball v t
  have hT : ∀ᶠ n in S.𝒰,∃ G : ℂ→ℝ,IntegrableOn G V ∧ ∫ x in V,G x≤ν*S.mass n ∧
      ∀ x∈V,0≤G x ∧ (I₁ n x≠I₂ n x→
        ‖S.qn n (I₁ n x)*deriv (I₁ n) x^2‖+
          ‖S.qn n (I₂ n x)*deriv (I₂ n) x^2‖-‖S.qn n x‖≤G x) := by
    filter_upwards [hI₁,hI₂,S.free v (2*t) hE] with n hn₁ hn₂ hf
    let Φ := fun x=>S.α n*I₁ n x+S.γ n
    let Ψ := fun x=>S.α n*I₂ n x+S.γ n
    have hFd : DifferentiableOn ℂ Φ V := ((hn₁.diff.mono hsub).const_mul _).add_const _
    have hGd : DifferentiableOn ℂ Ψ V := ((hn₂.diff.mono hsub).const_mul _).add_const _
    have hF₁ : ∀ x∈V,orbitPoint Deg.d (S.c n) (Φ x) (S.p n)=S.γ n+S.α n*x := by
      intro x hx
      change (f (S.c n))^[S.p n] (Φ x)=_
      rw [hn₁.right x (hsub hx),add_comm]
    have hF₂ : ∀ x∈V,orbitPoint Deg.d (S.c n) (Ψ x) (S.p n)=S.γ n+S.α n*x := by
      intro x hx
      change (f (S.c n))^[S.p n] (Ψ x)=_
      rw [hn₂.right x (hsub hx),add_comm]
    have hInj : InjOn (fun x=>orbitPoint Deg.d (S.c n) (Φ x) (S.p n)) V := by
      intro x hx y hy he
      change orbitPoint Deg.d (S.c n) (Φ x) (S.p n)=orbitPoint Deg.d (S.c n) (Φ y) (S.p n) at he
      rw [hF₁ x hx,hF₁ y hy] at he
      exact mul_left_cancel₀ (S.hα n) (add_left_cancel he)
    have hPole : ∀ x∈V,orbitPoint Deg.d (S.c n) (Φ x) (S.p n)∉range ((S.A n).fluxData (S.hz n)).b := by
      intro x hx he
      obtain ⟨i,hi⟩ := he
      rw [S.mark_mem,hF₁ x hx] at hi
      exact (hf x (ball_subset_closedBall (hsub hx))).1 _ (by simpa only [add_comm] using hi.symm)
    have hOv₁ := hn₁.forward_overlap (S.two_le n) (S.hα n) ht ht (by rw [←two_mul])
      (fun z hz i=>(hf z (ball_subset_closedBall hz)).1 i) hν₁
    have hOv₂ := hn₂.forward_overlap (S.two_le n) (S.hα n) ht ht (by rw [←two_mul])
      (fun z hz i=>(hf z (ball_subset_closedBall hz)).1 i) hν₂
    obtain ⟨G,hG,hM,hP⟩ := actual_two_cycle_chain_mass Deg.hd (S.hz n) (S.hm0 n) (S.A n)
      isOpen_ball hFd hGd (fun x hx=>(hF₁ x hx).trans (hF₂ x hx).symm) hInj hPole hOv₁ hOv₂
    refine ⟨G,hG,by simpa [ν,mass] using hM,?_⟩
    intro x hx
    refine ⟨(hP x hx).1,?_⟩
    intro hne
    have hne' : Φ x≠Ψ x := fun h=>hne (mul_left_cancel₀ (S.hα n) (add_right_cancel h))
    have hM' := (hP x hx).2 hne'
    have h1 := normalized_pullback_eq (S.hz n) (S.A n) (ω:=1) (S.hα n)
      ((hn₁.diff.mono hsub).differentiableAt (isOpen_ball.mem_nhds hx))
      (Eventually.of_forall fun w=>add_comm (S.α n*I₁ n w) (S.γ n))
    have h2 := normalized_pullback_eq (S.hz n) (S.A n) (ω:=1) (S.hα n)
      ((hn₂.diff.mono hsub).differentiableAt (isOpen_ball.mem_nhds hx))
      (Eventually.of_forall fun w=>add_comm (S.α n*I₂ n w) (S.γ n))
    have h3 := normalized_pullback_eq (S.hz n) (S.A n) (ω:=1) (K:=id) (S.hα n)
      differentiableAt_id (by filter_upwards [isOpen_ball.mem_nhds hx] with w hw using hF₁ w hw)
    have he1 : pulledCycle (S.hz n) (S.A n) Φ 0 x=S.qn n (I₁ n x)*deriv (I₁ n) x^2 := by
      simpa only [pulledCycle,orbitPoint_zero,one_mul,qn] using h1
    have he2 : pulledCycle (S.hz n) (S.A n) Ψ 0 x=S.qn n (I₂ n x)*deriv (I₂ n) x^2 := by
      simpa only [pulledCycle,orbitPoint_zero,one_mul,qn] using h2
    have he3 : pulledCycle (S.hz n) (S.A n) Φ (S.p n) x=S.qn n x := by
      simpa only [pulledCycle,one_mul,qn,deriv_id,id_eq,one_pow,mul_one] using h3
    rw [he1,he2,he3] at hM'
    exact hM'
  obtain ⟨G,hG⟩ := hT.choice
  exact ⟨ν,G,hG⟩

end OffOneBlow
end GeneralMultibrot.UnboundedA2
