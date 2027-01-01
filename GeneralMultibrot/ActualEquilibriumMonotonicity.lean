/- Pointwise monotonicity of the actual normalized harmonic annular
height when the inner hole stays fixed. Proved using a genuine
holomorphic lift between universal strips and the maximum principle. -/
module
public import GeneralMultibrot.ActualAnalyticRingLevel

@[expose] public section
noncomputable section
open Set Filter Topology Complex Metric Function
open scoped Real
namespace GeneralMultibrot.ActualEquilibriumMonotonicity
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualAnalyticRingLevel
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalStripAutomorphism
set_option maxHeartbeats 2500000

theorem marked_height_bounds {U K:Set ℂ}{C:RingCoordinates U K}
    (M:MarkedRingHeight C)(z:ℂ):0≤M.u z∧M.u z≤1:=by
  by_cases hz:z∈K
  · rw [M.low z hz];norm_num
  · by_cases hU:z∈U
    · exact ⟨(M.middle z ⟨hU,hz⟩).1.le,(M.middle z ⟨hU,hz⟩).2.le⟩
    · rw [M.high z hU];norm_num

/-- Enlarging the physical outer boundary weakly lowers every
normalized equilibrium value, not merely its total modulus. -/
theorem actual_marked_height_outer_mono {U V K:Set ℂ}
    {A:RingCoordinates U K}{B:RingCoordinates V K}
    (MA:MarkedRingHeight A)(MB:MarkedRingHeight B)
    (hU:IsOpen U)(hC:IsCompact (closure U))(hSub:U⊆V)(hK:K.Nonempty)(hKU:K⊆U):
    ∀ z,MB.u z≤MA.u z:=by
  intro z
  by_contra! hZ
  have hzU:z∈U:=by
    by_contra hn
    rw [MA.high z hn] at hZ
    exact (not_lt_of_ge (marked_height_bounds MB z).2) hZ
  let H:ℂ→ℝ:=fun y=>MB.u y-MA.u y
  have hH:Continuous H:=MB.cont.sub MA.cont
  obtain ⟨p,hp,hMax⟩:=hC.exists_isMaxOn ⟨z,subset_closure hzU⟩ hH.continuousOn
  have hPos:0<H p:=(sub_pos.mpr hZ).trans_le (hMax (subset_closure hzU))
  have hpY:p∈U\K:=by
    constructor
    · by_contra hn
      have he:=MA.high p hn
      dsimp [H] at hPos
      rw [he] at hPos
      linarith [(marked_height_bounds MB p).2]
    · intro hn
      dsimp [H] at hPos
      rw [MA.low p hn,MB.low p hn,sub_self] at hPos
      exact (lt_irrefl _) hPos
  obtain ⟨w₀,hw₀,hwP⟩:=A.chart.af.surj p hpY
  obtain ⟨v₀,hv₀,hvP⟩:=B.chart.af.surj p ⟨hSub hpY.1,hpY.2⟩
  have hMap:MapsTo A.P (S A.h) (V\K):=fun w hw=>
    ⟨hSub (A.chart.af.maps hw).1,(A.chart.af.maps hw).2⟩
  obtain ⟨T,Td,Tm,Te,-⟩:=B.chart.af.lift (S A.h) (isOpen_S A.h) (convex_S A.h)
    A.P A.chart.af.diff hMap w₀ hw₀ v₀ hv₀ (hvP.trans hwP.symm)
  let P:ℂ→ℂ:=fun w=>Complex.exp ((-I*(T w))/(B.h:ℂ)+(I*w)/(A.h:ℂ))
  have hPd:DifferentiableOn ℂ P (S A.h):=by
    dsimp [P]
    fun_prop
  have hNorm(w:ℂ)(hw:w∈S A.h):‖P w‖=Real.exp (H (A.P w)):=by
    dsimp [P]
    rw [norm_exp,Complex.add_re,Complex.div_ofReal_re,Complex.div_ofReal_re]
    congr 1
    dsimp [H]
    rw [show MB.u (A.P w)=(T w).im/B.h by rw [←Te w hw];exact MB.strip _ (Tm hw),
      MA.strip _ hw]
    simp [mul_re,sub_eq_add_neg,neg_div]
  have hM:IsMaxOn (norm∘P) (S A.h) w₀:=by
    intro w hw
    change ‖P w‖≤‖P w₀‖
    rw [hNorm w hw,hNorm w₀ hw₀,hwP]
    exact Real.exp_le_exp.mpr (hMax (subset_closure (A.chart.af.maps hw).1))
  have hConst:=Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_S A.h).isPreconnected (isOpen_S A.h) hPd hw₀ hM
  let O: Set ℂ:={y|MB.u y<H p/2}
  have hO:IsOpen O:=isOpen_lt MB.cont continuous_const
  have hKO:K⊆O:=fun y hy=>by change MB.u y<H p/2;rw [MB.low y hy];positivity
  have hOn:O∈𝓝ˢ K:=mem_nhdsSet_iff_exists.2 ⟨O,hO,hKO,subset_rfl⟩
  obtain ⟨e,he,hLow⟩:=A.chart.af.low O hOn
  let r:=min e A.h/2
  have hr:0<r:=half_pos (lt_min he A.chart.af.h_pos)
  have hre:r<e:=by dsimp [r];linarith [min_le_left e A.h]
  have hrh:r<A.h:=by dsimp [r];linarith [min_le_right e A.h,A.chart.af.h_pos]
  let w:ℂ:=(r:ℂ)*I
  have hw:w∈S A.h:=by change 0<w.im∧w.im<A.h;simpa [w] using And.intro hr hrh
  have hwo: A.P w∈O:=hLow w hw (by simpa [w] using hre)
  have hx:=congrArg norm (hConst hw)
  change ‖P w‖=‖P w₀‖ at hx
  rw [hNorm w hw,hNorm w₀ hw₀,hwP] at hx
  have hx' := Real.exp_injective hx
  have hNon:0≤MA.u (A.P w):=(marked_height_bounds MA _).1
  change MB.u (A.P w)<H p/2 at hwo
  dsimp [H] at hx' hPos hwo
  linarith

end GeneralMultibrot.ActualEquilibriumMonotonicity
