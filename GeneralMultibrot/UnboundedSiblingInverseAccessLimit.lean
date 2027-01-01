/- Every contracting interior inverse orbit at the same actual
periodic internal mark has the same physical limit as the
inward Koenigs access. This connects first-exit trapping to
the physical periodic mark, without Julia boundary extension. -/
module
public import GeneralMultibrot.UnboundedSiblingAngularAccess
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedSiblingInverseAccessLimit
open UnboundedPLYLin UnboundedSiblingAngularAccess
set_option maxHeartbeats 2500000

theorem inverse_orbit_access_limit {G A L ψ:ℂ→ℂ} {b z:ℂ} {R β ρ:ℝ}
    (hR:0<R) (hβ:1<β) (hρ0:0≤ρ) (hρ1:ρ<1)
    (hLA:AnalyticAt ℂ L 0) (hL0:L 0=b) (hLD:deriv L 0≠0)
    (hEq:∀ᶠ w:ℂ in 𝓝 0,G (L w)=L ((β:ℂ)*w))
    (hSign:∀ᶠ w:ℂ in 𝓝 0,‖L w‖<1↔w.im<0)
    (hA0:A b=b) (hAM:MapsTo A (ball b R) (ball b R))
    (hAIn:MapsTo A (ball b R∩ball 0 1) (ball b R∩ball 0 1))
    (hAL:∀ w∈ball b R,‖A w-b‖≤ρ*‖w-b‖)
    (hInv:∀ w∈ball b R,G (A w)=w)
    (hψ:DifferentiableOn ℂ ψ (ball 0 1)) {B:ℝ}
    (hBound:∀ w∈ball (0:ℂ) 1,‖ψ w‖≤B)
    (hLand:Tendsto (fun t:ℝ=>ψ (L (-I*(t:ℂ)))) (𝓝[>] (0:ℝ)) (𝓝 z))
    {v:ℂ} (hv:v∈ball b R∩ball 0 1):
    Tendsto (fun n:ℕ=>ψ (A^[n] v)) atTop (𝓝 z) := by
  let x:ℕ→ℂ:=fun n=>A^[n] v
  have hx(n:ℕ):x n∈ball b R∩ball 0 1:=(hAIn.iterate n) hv
  have hxRec(n:ℕ):x (n+1)=A (x n):=by simp [x,iterate_succ_apply']
  have hxEq(n:ℕ):G (x (n+1))=x n:=by rw [hxRec,hInv _ (hx n).1]
  have hN(n:ℕ):‖x n-b‖≤ρ^n*‖v-b‖:=by
    induction n with
    | zero=>simp [x]
    | succ n ih=>
      rw [hxRec,pow_succ]
      exact (hAL _ (hx n).1).trans (by nlinarith [mul_le_mul_of_nonneg_left ih hρ0])
  have hxLim:Tendsto x atTop (𝓝 b):=tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero_norm (fun n=>by simpa using hN n) (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const ‖v-b‖))
  obtain ⟨M,hMA,hM0,hMD,hLeft,hRight⟩:=exists_local_inverse hLA hL0 hLA.differentiableAt.hasDerivAt hLD
  have hMlim:Tendsto (fun n=>M (x n)) atTop (𝓝 0):=by simpa [hM0,Function.comp_def] using hMA.continuousAt.tendsto.comp hxLim
  have hBMlim:Tendsto (fun n=>(β:ℂ)*M (x n)) atTop (𝓝 0):=by simpa using hMlim.const_mul (β:ℂ)
  have hAll:∀ᶠ n in atTop,L (M (x n))=x n ∧ G (L (M (x n)))=L ((β:ℂ)*M (x n)) ∧
      (‖L (M (x n))‖<1↔(M (x n)).im<0) ∧ M (L ((β:ℂ)*M (x n)))=(β:ℂ)*M (x n):=
    (hxLim.eventually hRight).and ((hMlim.eventually hEq).and
      ((hMlim.eventually hSign).and (hBMlim.eventually hLeft)))
  obtain ⟨N,hNall⟩:=eventually_atTop.1 hAll
  have hMrec(n:ℕ)(hn:N≤n):M (x n)=(β:ℂ)*M (x (n+1)):=by
    have h:=hNall (n+1) (by omega)
    have he:=h.2.1
    rw [h.1] at he
    rw [hxEq] at he
    rw [he,h.2.2.2]
  have hV:(M (x N)).im<0:=by
    have h:=hNall N le_rfl
    exact h.2.2.1.1 (by rw [h.1];exact mem_ball_zero_iff.1 (hx N).2)
  have hβ0:0<β:=zero_lt_one.trans hβ
  have hβC:(β:ℂ)≠0:=by exact_mod_cast hβ0.ne'
  have hMform(j:ℕ):M (x (N+j))=((β:ℂ)⁻¹)^j*M (x N):=by
    induction j with
    | zero=>simp
    | succ j ih=>
      have he:=hMrec (N+j) (by omega)
      rw [←Nat.add_assoc]
      calc
        _=(β:ℂ)⁻¹*M (x (N+j)):=by rw [he];field_simp [hβC]
        _=_:=by rw [ih,pow_succ];ring
  have hOrbit(j:ℕ):x (N+j)=L ((((β⁻¹)^j:ℝ):ℂ)*M (x N)):=by
    rw [Complex.ofReal_pow,Complex.ofReal_inv,←hMform]
    exact (hNall (N+j) (by omega)).1.symm
  have hLim: Tendsto (fun j:ℕ=>(β⁻¹)^j) atTop (𝓝 0):=
    tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 hβ0.le) (inv_lt_one_of_one_lt₀ hβ)
  have hAng:=inward_angular_sequence hLA (hSign.mono fun w hw h=>mem_ball_zero_iff.2 (hw.2 h))
    hψ hBound hLand (fun j=>pow_pos (inv_pos.2 hβ0) j) hLim hV
  have hTail:Tendsto (fun j:ℕ=>ψ (x (N+j))) atTop (𝓝 z):=by
    apply hAng.congr'
    exact Eventually.of_forall fun j=>by
      change ψ (L ((((β⁻¹)^j:ℝ):ℂ)*M (x N)))=ψ (x (N+j))
      rw [hOrbit]
  exact (tendsto_add_atTop_iff_nat N).1 (by simpa [Nat.add_comm] using hTail)

end GeneralMultibrot.UnboundedSiblingInverseAccessLimit
