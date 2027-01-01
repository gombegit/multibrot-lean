/- RECONSTRUCTED AFTER VOLUME ROLLBACK: unverified source; original theorem previously checked, this reconstruction requires a fresh Lean check. -/
/- True all-d angular channel selection of a periodic little value
petal. Every interior returned access lies in an actual interval
with genuine preimage-mark endpoints. The d=2 two-edge conclusion
is deliberately NOT asserted. -/
module
public import GeneralMultibrot.ActualCompleteRawStrip
public import GeneralMultibrot.ActualPartialGateInterval
public import GeneralMultibrot.ActualNarrowPhysicalChain
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualCompleteRawStrip
open GeneralMultibrot.ActualPartialGateInterval GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualRawSectorTarget GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualRawBoundaryPairs GeneralMultibrot.ActualLandingPhasePeriod
open GeneralMultibrot.ActualTubeSheetSelection GeneralMultibrot.ActualMarkedRaySheet
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2700000

theorem actual_all_degree_raw_channel_nonfixed {d n:ℕ}(hd:2≤d)(hn:0 < n)
    {c a v b:ℂ}(hc:c∈multibrotSet d){Q W:Set ℂ}{A B H θ:ℝ}
    (hH:0 < H)(hAB:A < B)(hB1:B < A+1)
    (hA:A∈landingAngles d hd c a)(hB:B∈landingAngles d hd c a)
    (hPA:(phaseAngle A)^(d^n)=phaseAngle A)(hPB:(phaseAngle B)^(d^n)=phaseAngle B)
    (M:MarkedStrip hd c n a A B H Q W)
    (hW:W=connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' sectorBelow hd c A B H a) b)
    (hReg:a∉criticalValueSet d c n)(hv:v∈Q)(hva:(criticalIter d c)^[n] v≠a)
    (hθ:θ∈landingAngles d hd c v)(hθI:θ∈Ioo A B):
    ∃k:ℤ,∃U V:ℝ,
      U=(A+k)/(d:ℝ)^n∧V=(B+k)/(d:ℝ)^n∧A≤U∧U < θ∧θ < V∧V≤B∧
      physicalStrip hd c '' (Ioo 0 (H/(d:ℝ)^n)×ˢ Ioo U V)⊆W∧
      ∃i j:Fin d,U∈landingAngles d hd c (M.x i)∧V∈landingAngles d hd c (M.x j):=by
  let f:=criticalIter d c
  let D:ℝ:=(d:ℝ)^n
  have hD:0 < D:=by dsimp[D];positivity
  have hAL:Tendsto (fun s=>physicalStrip hd c (s,A)) (𝓝[>]0) (𝓝 a):=by simp only[physicalStrip_eq_angle_ray];exact hA
  have hBL:Tendsto (fun s=>physicalStrip hd c (s,B)) (𝓝[>]0) (𝓝 a):=by simp only[physicalStrip_eq_angle_ray];exact hB
  have hθL:Tendsto (fun s=>physicalStrip hd c (s,θ)) (𝓝[>]0) (𝓝 v):=by simp only[physicalStrip_eq_angle_ray];exact hθ
  have hvW:v∈W:=M.punctured_source ⟨hv,by
    intro h
    have hh:=M.filled_fiber ▸ h
    exact hva hh.2⟩
  have hSector:=dynamical_ray_pair_two_components hd hc hAB hB1 hAL hBL
  have hOpen:IsOpen (sectorBelow hd c A B H a):=hSector.1.inter
    (isOpen_lt ((continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)) continuous_const)
  have hWo:IsOpen W:=hW.symm ▸ (hOpen.preimage (return_continuous d c n)).connectedComponentIn
  obtain ⟨t,ht,htW⟩:=((show ∀ᶠ t:ℝ in 𝓝[>]0,t∈Ioo 0 (H/D) from Ioo_mem_nhdsGT (div_pos hH hD)).and (hθL.eventually (hWo.mem_nhds hvW))).exists
  have hMap:MapsTo (f^[n]) W (sectorBelow hd c A B H a):=by rw[hW];exact connectedComponentIn_subset _ _
  have hF:=hMap htW
  rw[physicalStrip_iterate hd hc ht.1] at hF
  obtain ⟨k,hk⟩:=actual_inside_positive_angle_normalization hd hc hAB hB1 hA hB (mul_pos hD ht.1) hF.1
  let U:ℝ:=(A+k)/D
  let V:ℝ:=(B+k)/D
  have hU:D*U=A+k:=by dsimp[U];field_simp
  have hV:D*V=B+k:=by dsimp[V];field_simp
  have hUθ:U < θ:=(div_lt_iff₀ hD).2 (by linarith[hk.1])
  have hθV:θ < V:=(lt_div_iff₀ hD).2 (by linarith[hk.2])
  have hPA':phaseAngle (D*A)=phaseAngle A:=by rw[show D=(d^n:ℕ) by dsimp[D];norm_cast,phaseAngle_pow];exact hPA
  have hPB':phaseAngle (D*B)=phaseAngle B:=by rw[show D=(d^n:ℕ) by dsimp[D];norm_cast,phaseAngle_pow];exact hPB
  obtain ⟨jA,hjA⟩:=phaseAngle_eq_iff.1 hPA'
  obtain ⟨jB,hjB⟩:=phaseAngle_eq_iff.1 hPB'
  have hAU:A≤U:=by
    have he:=mul_lt_mul_of_pos_left (hθI.1.trans hθV) hD
    rw[hV,hjA] at he
    have hf:(jA:ℝ) < (k:ℝ)+1:=by linarith
    have hg:jA < k+1:=by exact_mod_cast hf
    apply le_of_mul_le_mul_left _ hD
    rw[hU,hjA]
    have hh:(jA:ℝ)≤(k:ℝ):=by exact_mod_cast (show jA≤k by omega)
    linarith
  have hVB:V≤B:=by
    have he:=mul_lt_mul_of_pos_left (hUθ.trans hθI.2) hD
    rw[hU,hjB] at he
    have hf:(k:ℝ) < (jB:ℝ)+1:=by linarith
    have hg:k < jB+1:=by exact_mod_cast hf
    apply le_of_mul_le_mul_left _ hD
    rw[hV,hjB]
    have hh:(k:ℝ)≤(jB:ℝ):=by exact_mod_cast (show k≤jB by omega)
    linarith
  let S:=physicalStrip hd c '' (Ioo 0 (H/D)×ˢIoo U V)
  have hSpre:IsPreconnected S:=(isPreconnected_Ioo.prod isPreconnected_Ioo).image _
    ((continuousOn_physicalStrip hd hc).mono fun _ h=>h.1.1)
  have hSmap:S⊆f^[n] ⁻¹' sectorBelow hd c A B H a:=by
    rintro z ⟨⟨s,u⟩,⟨hs,hu⟩,rfl⟩
    change f^[n] (physicalStrip hd c (s,u))∈sectorBelow hd c A B H a
    rw[physicalStrip_iterate hd hc hs.1]
    have hLo:=mul_lt_mul_of_pos_left hu.1 hD
    have hHi:=mul_lt_mul_of_pos_left hu.2 hD
    rw[hU] at hLo
    rw[hV] at hHi
    have hAngle:D*u-k∈Ioo A B:=⟨by linarith,by linarith⟩
    have he:=physical_turn hd c (D*s) (D*u-k) k
    rw[show D*u-(k:ℝ)+k=D*u by ring] at he
    change physicalStrip hd c (D*s,D*u)∈sectorBelow hd c A B H a
    rw[he]
    refine ⟨hSector.2.2.2.2.1 ⟨(D*s,D*u-k),⟨mul_pos hD hs.1,hAngle⟩,rfl⟩,?_⟩
    change greenPotential d c (physicalStrip hd c (D*s,D*u-k)) < H
    rw[physicalStrip_green hd hc (mul_pos hD hs.1),mul_comm D s]
    exact (lt_div_iff₀ hD).1 hs.2
  have hSW:S⊆W:=by
    have e:W=connectedComponentIn (f^[n] ⁻¹' sectorBelow hd c A B H a) (physicalStrip hd c (t,θ)):=by
      rw[hW];exact connectedComponentIn_eq (hW ▸ htW)
    rw[e]
    exact hSpre.subset_connectedComponentIn ⟨(t,θ),⟨ht,⟨hUθ,hθV⟩⟩,rfl⟩ hSmap
  have hUP:(phaseAngle U)^(d^n)=phaseAngle A:=by
    rw[←phaseAngle_pow,show (d^n:ℕ)*U=D*U by dsimp[D];norm_cast,hU,phaseAngle_add_int]
  have hVP:(phaseAngle V)^(d^n)=phaseAngle B:=by
    rw[←phaseAngle_pow,show (d^n:ℕ)*V=D*V by dsimp[D];norm_cast,hV,phaseAngle_add_int]
  have hEnd (u:ℝ)(hu:u=U∨u=V)(A':ℝ)(hA':Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle A')) (𝓝[>]0) (𝓝 a))
      (hPow:(phaseAngle u)^(d^n)=phaseAngle A'):
      ∃i:Fin d,u∈landingAngles d hd c (M.x i):=by
    obtain ⟨e,he⟩:=exact_iterate_landing_preimages hd (globalChart d hd) hc (norm_phaseAngle A') n hReg hA'
    let w:=e ⟨phaseAngle u,hPow⟩
    have hw:Tendsto (fun s=>physicalStrip hd c (s,u)) (𝓝[>]0) (𝓝 (w:ℂ)):=by
      simp only[physicalStrip_eq_angle_ray]
      exact he ⟨phaseAngle u,hPow⟩
    have hClose (s:ℝ)(hs:s∈Ioo 0 (H/D)):physicalStrip hd c (s,u)∈closure W:=by
      have hU1:U < V:=hUθ.trans hθV
      have huC:u∈closure (Ioo U V):=by rw[closure_Ioo hU1.ne];rcases hu with rfl|rfl <;> exact ⟨by linarith,by linarith⟩
      have hP:ContinuousAt (physicalStrip hd c) (s,u):=(continuousOn_physicalStrip hd hc).continuousAt
        ((isOpen_lt continuous_const continuous_fst).mem_nhds (show (0:ℝ) < (s,u).1 from hs.1))
      have hg:ContinuousAt (fun r:ℝ=>physicalStrip hd c (s,r)) u:=hP.comp (continuous_const.prodMk continuous_id).continuousAt
      have hsImg:(fun r:ℝ=>physicalStrip hd c (s,r)) '' Ioo U V⊆W:=by
        rintro z ⟨a,ha,rfl⟩;exact hSW ⟨(s,a),⟨hs,ha⟩,rfl⟩
      exact closure_mono hsImg (mem_closure_image hg huC)
    have hwW:(w:ℂ)∈closure W:=isClosed_closure.mem_of_tendsto hw ((show ∀ᶠ t:ℝ in 𝓝[>]0,t∈Ioo 0 (H/D) from Ioo_mem_nhdsGT (div_pos hH hD)).mono fun s hs=>hClose s hs)
    have hwF:f^[n] (w:ℂ)=a:=w.2
    obtain ⟨i,hi⟩: (w:ℂ)∈range M.x:=M.boundary_fiber.symm ▸ ⟨hwW,hwF⟩
    exact ⟨i,by rw[hi];simpa only[physicalStrip_eq_angle_ray,landingAngles,mem_setOf_eq] using hw⟩
  obtain ⟨i,hi⟩:=hEnd U (Or.inl rfl) A hA hUP
  obtain ⟨j,hj⟩:=hEnd V (Or.inr rfl) B hB hVP
  exact ⟨k,U,V,rfl,rfl,hAU,hUθ,hθV,hVB,hSW,i,j,hi,hj⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
