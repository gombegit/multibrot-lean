/- Every normalized marked beta-window with its genuine inverse
marker family provides physical marked windows in any selected
positive old phase. This packages the exact same chosen base rays,
including their absolute reduced return powers. -/
module
public import GeneralMultibrot.ActualDLPhysicalWindowGeometry
public import GeneralMultibrot.ActualLandingPhasePeriod
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot.ActualDLPhysicalMarkContext GeneralMultibrot.ActualDLPhysicalMarkerPairs
open GeneralMultibrot.ActualDLPhysicalWindowGeometry GeneralMultibrot.ActualDLMaximalPruning
open GeneralMultibrot.ActualDLNormalizedWindowGeometry GeneralMultibrot.ActualLandingPhasePeriod
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualRayStripPullback
namespace GeneralMultibrot.ActualDLPhysicalWindowFromModel
set_option maxHeartbeats 2100000

/-- Exact original sectors from the complete normalized marker
geometry. All absolute endpoint return powers agree with ONE
actual original base pair. -/
theorem actual_physical_windows_of_normalized_geometry {d p q s k m l M:ℕ}{hd:2≤d}{c a:ℂ}
    (C:Context d p q hd c a)(hM:0<M)(hMD:2*M<d^s)
    (B:RaySector hd a)(hB:(criticalIter d a)^[m] B.x=C.J C.b)
    {y:ℂ}{u:ℝ}(hy:B.x≠y)(hu:u∈Ioo B.A B.B)
    (hyR:(criticalIter d a)^[l] y=C.J C.b)(huRay:u∈landingAngles d hd a y)
    (Q:Fin (d^s)→RaySector hd a)
    (hQ:∀j,(Q j).A=(B.A+j.val)/(d:ℝ)^s∧(Q j).B=(B.B+j.val)/(d:ℝ)^s∧
      (criticalIter d a)^[s] (Q j).x=B.x)
    (V:RaySector hd a)(hV:(criticalIter d a)^[k] V.x=C.J C.b)
    (hQI:Injective (fun i=>(Q i).x))(hQV:∀i,(Q i).x≠V.x)
    (hQO:StrictMono (fun i=>(Q i).A))(hQ1:∀i,(Q i).A<(Q ⟨0,by omega⟩).A+1)
    (hRight:(Q ⟨M,by omega⟩).A<V.B)(hLeft:V.A+1<(Q ⟨d^s-M,by omega⟩).A)
    {E:Set ℂ}(hEG:E⊆filledJuliaSet d a)(hQmat:∀i,(Q i).x∈E∧Disjoint E (Q i).reg)
    (hVE:V.x∈E)(hMat:(E∩V.reg).Nonempty∧(E∩V.opp.reg).Nonempty):
    let X:=C.K∩C.H⁻¹'E
    ∃P:MarkedSector C m B,∃G:Fin (d^s)→RaySector hd c,∃W:RaySector hd c,
      Injective (fun i=>(G i).x)∧
      (∀i,(G i).x∈X∧Disjoint X (G i).reg∧closure (G i).reg∩X={(G i).x}∧
        C.H (G i).x=(Q i).x∧C.H ''(X∩(G i).reg)=E∩(Q i).reg∧
        (criticalIter d c)^[p*s] (G i).x=P.S.x∧
        (phaseAngle (G i).A)^(d^(p*s))=phaseAngle P.S.A∧(phaseAngle (G i).B)^(d^(p*s))=phaseAngle P.S.B)∧
      (∀i,(G i).x≠W.x)∧W.x∈X∧C.H W.x=V.x∧
      C.H ''(X∩W.reg)=E∩V.reg∧C.H ''(X∩W.opp.reg)=E∩V.opp.reg∧
      (X∩W.reg).Nonempty∧(X∩W.opp.reg).Nonempty∧
      StrictMono (fun i=>(G i).A)∧(∀i,(G i).A<(G ⟨0,by omega⟩).A+1)∧
      (G ⟨M,by omega⟩).A<W.B∧W.A+1<(G ⟨d^s-M,by omega⟩).A:=by
  obtain ⟨T⟩:=Mark.lift (C:=C) hyR huRay
  obtain ⟨P⟩:=MarkedSector.lift hB hy hu T
  obtain ⟨R,hRet⟩:=actual_marked_sector_inverse_family C B P hy hu T Q hQ
  obtain ⟨G,W,hAll⟩:=actual_physical_window_marker_geometry C hM hMD B P Q R hRet V hV hQI hQV hQO hQ1 hRight hLeft hEG hQmat hVE hMat
  exact ⟨P,G,W,hAll⟩

/-- A true divided landed model ray hits the old dividing mark
in exactly the specified number of image steps (not an assumed
symbolic external-angle word). -/
theorem actual_divided_model_ray_return {d:ℕ}{hd:2≤d}{a b z:ℂ}(ha:a∈multibrotSet d)
    {A:ℝ}(hA:A∈landingAngles d hd a b)(k:ℕ)(hL:A/(d:ℝ)^k∈landingAngles d hd a z):
    (criticalIter d a)^[k] z=b:=by
  have hPhase:(phaseAngle (A/(d:ℝ)^k))^(d^k)=phaseAngle A:=by
    simpa only[Nat.cast_zero,add_zero] using inverse_bin_phase hd k A 0
  exact tendsto_nhds_unique (hPhase ▸ image_ray_lands hd (globalChart d hd) ha (norm_phaseAngle _) k hL) hA

/-- A true twice-divided model ray is strictly within the first
zero window and lands at another point. It supplies the interior
witness needed to orient every inverse physical sector. -/
theorem actual_model_beta_interior_witness {d:ℕ}{hd:2≤d}{a b x y:ℂ}(ha:a∈multibrotSet d)
    {A B:ℝ}(hA:A<0)(hB:0<B)(hAL:A∈landingAngles d hd a b)
    (hX:criticalIter d a x=b)(hne:x≠b)
    (hx:A/(d:ℝ)∈landingAngles d hd a x)(hy:A/(d:ℝ)^2∈landingAngles d hd a y):
    x≠y∧(criticalIter d a)^[2] y=b∧A/(d:ℝ)^2∈Ioo (A/d) (B/d):=by
  have hR:(criticalIter d a)^[2] y=b:=actual_divided_model_ray_return ha hAL 2 hy
  have hRay:A/(d:ℝ)/(d:ℝ)∈landingAngles d hd a y:=by rw[div_div,←pow_two];exact hy
  have hF:criticalIter d a y=x:=by
    simpa only[iterate_one] using actual_divided_model_ray_return ha hx 1 (by simpa only[pow_one] using hRay)
  have hXY:x≠y:=by intro e;exact hne (hF.symm.trans (e ▸ hX))
  have hD:0<(d:ℝ):=by positivity
  have hD1:1<(d:ℝ):=by exact_mod_cast (show 1<d from hd)
  refine ⟨hXY,hR,?_,?_⟩
  · rw[pow_two,←div_div]
    apply (lt_div_iff₀ hD).2
    rw[div_mul_cancel₀ _ hD.ne']
    exact (lt_div_iff₀ hD).2 (by simpa only[mul_one] using mul_lt_mul_of_neg_left hD1 hA)
  · exact (div_neg_of_neg_of_pos hA (pow_pos hD _)).trans (div_pos hB hD)

end GeneralMultibrot.ActualDLPhysicalWindowFromModel
