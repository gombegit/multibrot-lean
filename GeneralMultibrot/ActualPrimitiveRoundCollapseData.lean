/- Actual localized compact collapse data from genuine ordinary exterior
coordinates. On the positive collar this is an explicit radial
homeomorphism all the way to the outer physical circle. No inner
Carathéodory extension, and no arbitrary annulus uniformization, is used.
Reconstructed proof draft; fresh kernel verification pending. -/
module
public import GeneralMultibrot.ActualPrimitiveLocalCollapse
public import GeneralMultibrot.ActualPrimitiveRoundHost
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Classical
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.ActualPrimitiveRoundHost
open GeneralMultibrot.ExteriorWinding (exterior)
open GeneralMultibrot.ActualPrimitiveLocalCollapse
namespace GeneralMultibrot.ActualPrimitiveRoundCollapseData
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000

/-- An ordinary round sublevel is a genuine Jordan host. Its positive
collar is radially parametrized by the literal outer contour. -/
theorem actual_round_collapse_data {K:Set ℂ}{φ θ:ℂ→ℂ}
    (hK:IsCompact K)(hConn:IsPreconnected K)(hN:K.Nonempty)(E:ExteriorPair K φ θ)
    {r:ℝ}(hr:1<r){x:ℂ}(hx:x∈K):
    ∃D:Data (roundInside K θ r) K,D.x=x:=by
  let U:=roundInside K θ r
  have hJ:=actual_round_disk_jordan hK hN E hr
  rcases hJ with ⟨hJ,hKU,hCl,hFr⟩
  change TauCeti.IsJordanDomain U at hJ
  change K⊆U at hKU
  change closure U=closedOrdinaryDisk K θ r at hCl
  change frontier U=φ '' sphere 0 r at hFr
  have hI:U=TauCeti.filledHull (frontier U)\frontier U:=
    hJ.isJordanCurve_frontier.eq_filledHull_sdiff_of_isOpen_of_isBounded hJ.isOpen hJ.isBounded
  have hxI:x∈TauCeti.filledHull (frontier U)\frontier U:=by rw[←hI];exact hKU hx
  obtain ⟨β,hβ0,_,hβB,_⟩:=hJ.isJordanCurve_frontier.exists_homeomorph_image_sphere_of_mem hxI
  let H:=↥(Ioc (0:ℝ) 1)
  let B:=↥(frontier U)
  let X:=↥(closure U\K)
  have hr0:0<r:=one_pos.trans hr
  have hR(u:B):u.val∉K∧‖θ u.val‖=r:=by
    have hu:u.val∈φ '' sphere 0 r:=by rw[←hFr];exact u.2
    obtain ⟨w,hw,he⟩:=hu
    have hwE:w∈exterior:=by change 1<‖w‖;rw[mem_sphere_zero_iff_norm.1 hw];exact hr
    rw[←he,E.left w hwE]
    exact ⟨E.phi_maps hwE,mem_sphere_zero_iff_norm.1 hw⟩
  have hX(z:X):1<‖θ z.val‖∧‖θ z.val‖≤r:=by
    have hz:z.val∈closedOrdinaryDisk K θ r:=by rw[←hCl];exact z.2.1
    change radius K θ z.val≤r at hz
    rw[radius,if_neg z.2.2] at hz
    exact ⟨E.theta_maps z.2.2,hz⟩
  let q:H × B→ℂ:=fun tu=>(((1+(tu.1:ℝ)*(r-1))/r:ℝ):ℂ)*θ tu.2
  have hqN(tu:H × B):‖q tu‖=1+(tu.1:ℝ)*(r-1):=by
    have hpos:0<1+(tu.1:ℝ)*(r-1):=by
      linarith[mul_pos tu.1.2.1 (sub_pos.2 hr)]
    dsimp[q]
    rw[norm_mul,norm_real,Real.norm_of_nonneg (div_nonneg hpos.le hr0.le),(hR tu.2).2,div_mul_cancel₀ _ hr0.ne']
  have hq(tu:H × B):q tu∈exterior:=by
    change 1<‖q tu‖
    rw[hqN]
    linarith[mul_pos tu.1.2.1 (sub_pos.2 hr)]
  let L:H × B→X:=fun tu=>⟨φ (q tu),by
    refine ⟨?_,E.phi_maps (hq tu)⟩
    rw[hCl]
    change radius K θ (φ (q tu))≤r
    rw[radius,if_neg (E.phi_maps (hq tu)),E.left _ (hq tu),hqN]
    nlinarith[mul_le_mul_of_nonneg_right tu.1.2.2 (sub_nonneg.2 hr.le)]⟩
  let t:X→H:=fun z=>⟨(‖θ z.val‖-1)/(r-1),div_pos (sub_pos.2 (hX z).1) (sub_pos.2 hr),
    (div_le_iff₀ (sub_pos.2 hr)).2 (by linarith[(hX z).2])⟩
  let w:X→ℂ:=fun z=>((r/‖θ z.val‖:ℝ):ℂ)*θ z.val
  have hwN(z:X):‖w z‖=r:=by
    have hn:0<‖θ z.val‖:=one_pos.trans (hX z).1
    dsimp[w]
    rw[norm_mul,norm_real,Real.norm_of_nonneg (div_nonneg hr0.le hn.le),div_mul_cancel₀ _ hn.ne']
  have hwE(z:X):w z∈exterior:=by change 1<‖w z‖;rw[hwN];exact hr
  let v:X→B:=fun z=>⟨φ (w z),by rw[hFr];exact ⟨w z,mem_sphere_zero_iff_norm.2 (hwN z),rfl⟩⟩
  let inv:X→H × B:=fun z=>(t z,v z)
  have hθL(u:H × B):θ (L u).val=q u:=E.left _ (hq u)
  have hθv(z:X):θ (v z).val=w z:=E.left _ (hwE z)
  have hli:LeftInverse inv L:=by
    intro u
    apply Prod.ext
    · apply Subtype.ext
      change (‖θ (L u).val‖-1)/(r-1)=(u.1:ℝ)
      rw[hθL,hqN]
      field_simp
      <;> ring
    · apply Subtype.ext
      change φ (w (L u))=u.2.val
      rw[←E.right u.2.val (hR u.2).1]
      congr 1
      dsimp[w]
      rw[hθL,hqN]
      dsimp[q]
      have hN:0<1+(u.1:ℝ)*(r-1):=by linarith[mul_pos u.1.2.1 (sub_pos.2 hr)]
      rw[←mul_assoc,←Complex.ofReal_mul,show (r/(1+(u.1:ℝ)*(r-1)))*((1+(u.1:ℝ)*(r-1))/r)=1 by field_simp[hN.ne',hr0.ne'],Complex.ofReal_one,one_mul]
  have hri:RightInverse inv L:=by
    intro z
    apply Subtype.ext
    change φ (q (inv z))=z.val
    rw[←E.right z.val z.2.2]
    congr 1
    have hn:0<‖θ z.val‖:=one_pos.trans (hX z).1
    change (((1+((t z:ℝ))*(r-1))/r:ℝ):ℂ)*θ (v z).val=θ z.val
    rw[hθv]
    dsimp[t,w]
    rw[show 1+(‖θ z.val‖-1)/(r-1)*(r-1)=‖θ z.val‖ by rw[div_mul_cancel₀ _ (sub_pos.2 hr).ne'];ring]
    rw[←mul_assoc,←Complex.ofReal_mul,show (‖θ z.val‖/r)*(r/‖θ z.val‖)=1 by field_simp[hn.ne',hr0.ne'],Complex.ofReal_one,one_mul]
  have hθB:Continuous (fun u:B=>θ u.val):=by
    exact E.theta_diff.continuousOn.comp_continuous continuous_subtype_val (fun u=>(hR u).1)
  have hθX:Continuous (fun z:X=>θ z.val):=
    E.theta_diff.continuousOn.comp_continuous continuous_subtype_val (fun z=>z.2.2)
  have hcq:Continuous q:=by
    unfold q
    exact (Complex.continuous_ofReal.comp (((continuous_const.add
      ((continuous_subtype_val.comp continuous_fst).mul continuous_const))).div_const r)).mul
      (hθB.comp continuous_snd)
  have hcL:Continuous L:=
    (E.phi_diff.continuousOn.comp_continuous hcq hq).subtype_mk _
  have hct:Continuous t:=(((hθX.norm.sub continuous_const).div_const (r-1))).subtype_mk _
  have hcw:Continuous w:=
    (Complex.continuous_ofReal.comp (continuous_const.div hθX.norm
      (fun z=>(one_pos.trans (hX z).1).ne'))).mul hθX
  have hcv:Continuous v:=(E.phi_diff.continuousOn.comp_continuous hcw hwE).subtype_mk _
  let η:H × B≃ₜX:=⟨⟨L,inv,hli,hri⟩,hcL,hct.prodMk hcv⟩
  have hOuter(u:B):(η (⟨1,one_pos,le_rfl⟩,u):ℂ)=u:=by
    change φ ((((1+(1:ℝ)*(r-1))/r:ℝ):ℂ)*θ u.val)=u.val
    rw[show (1+(1:ℝ)*(r-1))/r=1 by field_simp;ring]
    simpa using E.right u.val (hR u).1
  exact ⟨⟨β,hI.trans hβB.symm,η,hOuter,hK,hKU,hβ0.symm▸hx⟩,hβ0⟩

end GeneralMultibrot.ActualPrimitiveRoundCollapseData
