/- Exact source §13.2 exponent budget, preserving the two ordinary
loop classes rather than weakening both by their maximal period factor.
The far class may use designated separation only AFTER the filled physical
marked-cover transfer is established. -/
module
public import GeneralMultibrot.UnboundedActualOrdinaryExponent
public import GeneralMultibrot.UnboundedPreimagePLYLoopWitness
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open scoped Real
open GeneralMultibrot.ActualOrdinaryExponent GeneralMultibrot.UnboundedOrdinaryPreimageCopyTransfer
open GeneralMultibrot.UnboundedPreimagePLYLoopWitness
open GeneralMultibrot.UnboundedQuantitative GeneralMultibrot.ActualDynamicalRayOrder
namespace GeneralMultibrot.UnboundedOrdinaryExponentBudget
set_option maxHeartbeats 1000000

/-- Designated-distance scalar far input; no assertion of physical
navigation on the old all-root-punctured collar. -/
theorem designated_far_exponent_inputs {Cs Dlift:ℝ}(hCs:1≤Cs)(hLift:0≤Dlift):
    let b:=1/(10*Cs)
    ∃Q₀:ℕ,∀Q:ℕ,Q₀≤Q→1≤Q→∀η w μ:ℂ,‖η‖=1→
      ‖μ-η‖≤(Q:ℝ)^(-(1/4:ℝ))/2→‖w-η‖≤Dlift*‖μ-η‖→(Q:ℝ)^(-b)≤‖η-1‖→
      let δ:=(Q:ℝ)^(-b)
      1/(Q:ℝ)≤δ∧δ≤1∧δ≤‖η-1‖∧(Bd Q δ)^Cs≤2^Cs*(Q:ℝ)^(1/10:ℝ)∧‖w-η‖<((Bd Q δ)^Cs)⁻¹:=by
  dsimp only
  obtain ⟨Q₀,hQ₀⟩:=actual_ordinary_exponent_inputs (d:=2) (by omega) hCs hLift
    (show 0<(1:ℝ) by norm_num) (show 0<(1:ℝ) by norm_num)
  refine ⟨Q₀,?_⟩
  intro Q hQ hQ1 η w μ hη hμ hw hFar
  have hμ':‖μ-η^(2-1:ℕ)‖≤(Q:ℝ)^(-(1/4:ℝ))/2:=by simpa using hμ
  have hw':‖w-η‖≤Dlift*‖μ-η^(2-1:ℕ)‖:=by simpa using hw
  have hF:∀u:ℂ,u^(2-1:ℕ)=1→(Q:ℝ)^(-(1/(10*Cs)))≤‖η-u‖:=by
    intro u hu
    have he:u=1:=by simpa using hu
    simpa [he] using hFar
  have hOut:=(hQ₀ Q hQ hQ1 η w μ hη hμ' hw').1 hF
  exact ⟨hOut.1,hOut.2.1,hOut.2.2.1 1 (one_pow _),hOut.2.2.2.1,hOut.2.2.2.2⟩

/-- The previous-denominator loss is strictly below the common
1/10 budget; no power of the absolute period is introduced. -/
theorem actual_ordinary_loop_budget {d:ℕ}(hd:2≤d){Cs:ℝ}(hCs:1≤Cs){Q:ℕ}(hQ:1≤Q){m:ℕ}{ℓ:ℝ}
    (hCases:(m=1∧ℓ≤2^Cs*(Q:ℝ)^(1/10:ℝ))∨
      ((m:ℝ)≤(Q:ℝ)^(1/(30*Cs^2))∧ℓ≤(d:ℝ)^Cs*(Q:ℝ)^(1/(30*Cs)))) :
    (m:ℝ)*(1+ℓ)≤(1+max ((2:ℝ)^Cs) ((d:ℝ)^Cs))*(Q:ℝ)^(1/10:ℝ):=by
  have hQR:1≤(Q:ℝ):=by exact_mod_cast hQ
  have hQ0:0<(Q:ℝ):=by linarith
  let A:=max ((2:ℝ)^Cs) ((d:ℝ)^Cs)
  have hA:0≤A:=(Real.rpow_nonneg (by norm_num) Cs).trans (le_max_left _ _)
  rcases hCases with ⟨rfl,hℓ⟩|⟨hm,hℓ⟩
  · have hQe:1≤(Q:ℝ)^(1/10:ℝ):=Real.one_le_rpow hQR (by norm_num)
    have hL:ℓ≤A*(Q:ℝ)^(1/10:ℝ):=hℓ.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    push_cast
    dsimp [A] at hL hA
    nlinarith
  · let θ:=1/(30*Cs^2)
    let α:=1/(30*Cs)
    have hθ:0≤θ:=by dsimp [θ];positivity
    have hα:0≤α:=by dsimp [α];positivity
    have hsum:θ+α≤1/10:=by
      have hθ0:θ≤1/30:=by dsimp [θ];rw [div_le_div_iff₀ (by positivity) (by norm_num)];nlinarith
      have hα0:α≤1/30:=by dsimp [α];rw [div_le_div_iff₀ (by positivity) (by norm_num)];linarith
      linarith
    have hL:1+ℓ≤(1+A)*(Q:ℝ)^α:=by
      have hQα:=Real.one_le_rpow hQR hα
      have hL':ℓ≤A*(Q:ℝ)^α:=hℓ.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      nlinarith
    have hA1:0≤1+A:=by linarith
    calc
      (m:ℝ)*(1+ℓ)≤(m:ℝ)*((1+A)*(Q:ℝ)^α):=mul_le_mul_of_nonneg_left hL (by positivity)
      _≤(Q:ℝ)^θ*((1+A)*(Q:ℝ)^α):=mul_le_mul_of_nonneg_right hm (by positivity)
      _=(1+A)*(Q:ℝ)^(θ+α):=by rw [Real.rpow_add hQ0];ring
      _≤(1+A)*(Q:ℝ)^(1/10:ℝ):=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hQR hsum) hA1

/-- Literal whole-copy contraction with the 9/10 exponent in BOTH
ordinary cases, preserving the actual marked-loop hypotheses and using
open-map preimage components so the local chart may ramify. -/
theorem actual_ordinary_copy_nine_tenths {d:ℕ}(hd:2≤d){Cs t:ℝ}(hCs:1≤Cs)(ht:0<t):
    let A:=1+max ((2:ℝ)^Cs) ((d:ℝ)^Cs)
    ∃ Q₀:ℕ,1≤Q₀∧∀ Q:ℕ,Q₀≤Q→∀a:ℤ,∀N:Set ℂ,IsCompact N→IsPreconnected N→
      ∀P:ℂ→ℂ,∀ξ:ℂ,ξ=exp (2*π*I*(a/Q))→P ξ∈N→∀s M:ℝ,0≤s→0≤M→
      AnalyticOnNhd ℂ P (ball ξ t)→(¬∃z:ℂ,∀w∈ball ξ t,P w=z)→
      (∀w∈closedBall ξ t,‖deriv P w‖≤M*s)→
      (∀w∈connectedComponentIn (closedBall ξ ((Q:ℝ)^(-(1/4:ℝ))/2)∩P⁻¹' N) ξ,w≠ξ→
        ∃n m:ℕ,∃ℓ:ℝ,
          ((m=1∧ℓ≤2^Cs*(Q:ℝ)^(1/10:ℝ))∨
            ((m:ℝ)≤(Q:ℝ)^(1/(30*Cs^2))∧ℓ≤(d:ℝ)^Cs*(Q:ℝ)^(1/(30*Cs))))∧
          UnboundedPLYLoopWitness.ActualLoopWitness d hd n m Q a (P w) w ℓ)→
      N⊆P '' closedBall ξ (2*UnboundedPLYLoopWitness.PLYconstant d*(1+A)*(Q:ℝ)^(-(9/10:ℝ)))∧
      (∀x∈N,∀y∈N,‖x-y‖≤4*M*s*UnboundedPLYLoopWitness.PLYconstant d*(1+A)*(Q:ℝ)^(-(9/10:ℝ))):=by
  intro A
  have hA:0≤A:=by dsimp [A];have hh:=Real.rpow_nonneg (by norm_num:0≤(2:ℝ)) Cs;linarith [le_max_left ((2:ℝ)^Cs) ((d:ℝ)^Cs)]
  have hC:=UnboundedPLYLoopWitness.PLYconstant_nonneg hd
  obtain ⟨Q₀,hQ₀,hT⟩:=ordinary_preimage_copy_transfer hC hA ht (show 0≤(1/10:ℝ) by norm_num)
    (show 0≤(0:ℝ) by norm_num) (by norm_num)
  refine ⟨Q₀,hQ₀,?_⟩
  intro Q hQ a N hN hConn P ξ hξ hRoot s M hs hM hP hNe hDer hLoops
  have hQ1:1≤Q:=hQ₀.trans hQ
  have hB:=hT Q hQ N hN hConn P ξ hRoot s M hs hM hP hNe hDer
  have hOut:=hB (fun w hw hne=>by
    obtain ⟨n,m,ℓ,hCases,hW⟩:=hLoops w hw hne
    have hBudget:=actual_ordinary_loop_budget hd hCs hQ1 hCases
    refine ⟨1,(m:ℝ)*(1+ℓ)-1,by norm_num,by simp,?_,?_⟩
    · dsimp [A];linarith
    · have h:=hW.bound
      rw [←hξ] at h
      convert h using 1 <;> ring)
  norm_num at hOut ⊢
  exact hOut

end GeneralMultibrot.UnboundedOrdinaryExponentBudget
