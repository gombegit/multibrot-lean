/- Construct the original physical oriented ray-pair sector from
three genuine matched source/model rays, all with one global
normalized hybrid chart. One exact interior witness makes the
choice of angular lift and the physical material side unique. -/
module
public import GeneralMultibrot.ActualDLOrientedHybridSector
public import GeneralMultibrot.ActualDLHybridOrderedRepresentatives
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function Bornology
open GeneralMultibrot.ActualDLMaximalPruning GeneralMultibrot.ActualDLOrientedHybridSector
open GeneralMultibrot.ActualDLHybridOrderedRepresentatives GeneralMultibrot.ActualCharacteristicGapWidth
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualRayStripPullback
namespace GeneralMultibrot.ActualDLOrientedSectorRepresentative
set_option maxHeartbeats 1800000

/-- A true original oriented sector from the exact 3-ray marking.
The two source endpoint phases are not changed, only their real
representatives are normalized. Both material sides are exact. -/
theorem actual_source_sector_from_three_marked_rays {d:ℕ}{hd:2≤d}{c a z v:ℂ}
    (hc:c∈multibrotSet d)(ha:a∈multibrotSet d)
    {K:Set ℂ}(hK:IsCompact K)(hKG:K⊆filledJuliaSet d c)(hz:z∈K)(hv:v∈K)(hne:z≠v)
    (H:ℂ≃ₜℂ)(hImg:H ''K=filledJuliaSet d a)
    {α:ℂ}(hα:α≠0)(hSlope:Tendsto (fun w:ℂ=>H w/w) (cobounded ℂ) (𝓝 α))
    (S:RaySector hd a)(hSz:H z=S.x)
    {T A B C:ℝ}(hT:T∈landingAngles d hd a (H v))(hTI:T∈Ioo S.A S.B)
    (hA:A∈landingAngles d hd c z)(hB:B∈landingAngles d hd c z)(hC:C∈landingAngles d hd c v)
    (hAL:Tendsto (fun t=>globalPhi d hd a (H (physicalStrip hd c (t,A)))) (𝓝[>] 0) (𝓝 (phaseAngle S.A)))
    (hBL:Tendsto (fun t=>globalPhi d hd a (H (physicalStrip hd c (t,B)))) (𝓝[>] 0) (𝓝 (phaseAngle S.B)))
    (hCL:Tendsto (fun t=>globalPhi d hd a (H (physicalStrip hd c (t,C)))) (𝓝[>] 0) (𝓝 (phaseAngle T))):
    ∃R:RaySector hd c,R.x=z∧phaseAngle R.A=phaseAngle A∧phaseAngle R.B=phaseAngle B∧
      H ''(K∩R.reg)=filledJuliaSet d a∩S.reg∧H ''(K∩R.opp.reg)=filledJuliaSet d a∩S.opp.reg:=by
  let ι:=Option Bool
  let F:ι→ℝ:=fun i=>match i with | none=>A | some false=>C | some true=>B
  let G:ι→ℝ:=fun i=>match i with | none=>S.A | some false=>T | some true=>S.B
  have hLim(i:ι):Tendsto (fun t=>globalPhi d hd a (H (rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle (F i)) t)))
    (𝓝[>] 0) (𝓝 (phaseAngle (G i))):=by
      cases i with
      | none=>simpa only[physicalStrip_eq_angle_ray] using hAL
      | some i=>
        cases i
        · simpa only[physicalStrip_eq_angle_ray] using hCL
        · simpa only[physicalStrip_eq_angle_ray] using hBL
  have hCI(i:ι):G i∈Ico (G none) (G none+1):=by
    cases i with
    | none=>simp[G]
    | some i=>
      cases i
      · exact ⟨hTI.1.le,hTI.2.trans S.B1⟩
      · exact ⟨S.AB.le,S.B1⟩
  have hGs:Injective G:=by
    intro i j he
    cases i with
    | none=>
      cases j with
      | none=>rfl
      | some j=>
        cases j
        · exact False.elim (hTI.1.ne he)
        · exact False.elim (S.AB.ne he)
    | some i=>
      cases j with
      | none=>
        cases i
        · exact False.elim (hTI.1.ne he.symm)
        · exact False.elim (S.AB.ne he.symm)
      | some j=>
        cases i <;> cases j
        · rfl
        · exact False.elim (hTI.2.ne he)
        · exact False.elim (hTI.2.ne he.symm)
        · rfl
  have hGI:Injective (fun i=>phaseAngle (G i)):=by
    intro i j he
    change phaseAngle (G i)=phaseAngle (G j) at he
    obtain ⟨k,hk⟩:=phaseAngle_eq_iff.1 he
    have h1:(-1:ℝ)<k:=by linarith[(hCI i).1,(hCI j).2,hk]
    have h2:(k:ℝ)<1:=by linarith[(hCI i).2,(hCI j).1,hk]
    have h1':(-1:ℤ)<k:=by exact_mod_cast h1
    have h2':k<1:=by exact_mod_cast h2
    have hk0:k=0:=by omega
    apply hGs
    simpa only[hk0,Int.cast_zero,add_zero] using hk
  have hFI:Injective (fun i=>phaseAngle (F i)):=by
    intro i j he
    change phaseAngle (F i)=phaseAngle (F j) at he
    apply hGI
    have hh:=hLim i
    rw[he] at hh
    exact tendsto_nhds_unique hh (hLim j)
  obtain ⟨L,hLF,hL0,hLI,hLO⟩:=actual_hybrid_ordered_representatives hd hc ha hKG H.isHomeomorph hImg hα hSlope
    (none:ι) F G hFI hGI hCI hLim
  have hA':L none∈landingAngles d hd c z:=by
    obtain ⟨m,hm⟩:=hLF none
    rw[hm];exact landingAngles_add_int hA m
  have hB':L (some true)∈landingAngles d hd c z:=by
    obtain ⟨m,hm⟩:=hLF (some true)
    rw[hm];exact landingAngles_add_int hB m
  have hC':L (some false)∈landingAngles d hd c v:=by
    obtain ⟨m,hm⟩:=hLF (some false)
    rw[hm];exact landingAngles_add_int hC m
  have hA'C':L none<L (some false):=(hLO _ _).2 hTI.1
  have hC'B':L (some false)<L (some true):=(hLO _ _).2 hTI.2
  have hB1:L (some true)<L none+1:=by rw[hL0];exact (hLI _).2
  let R:RaySector hd c:=⟨z,L none,L (some true),hA'C'.trans hC'B',hB1,hA',hB'⟩
  have hRA:phaseAngle R.A=phaseAngle A:=by
    obtain ⟨m,hm⟩:=hLF none
    change phaseAngle (L none)=phaseAngle A
    rw[hm];exact phaseAngle_add_int A m
  have hRB:phaseAngle R.B=phaseAngle B:=by
    obtain ⟨m,hm⟩:=hLF (some true)
    change phaseAngle (L (some true))=phaseAngle B
    rw[hm];exact phaseAngle_add_int B m
  have hRA_L:Tendsto (fun t=>globalPhi d hd a (H (physicalStrip hd c (t,R.A)))) (𝓝[>] 0) (𝓝 (phaseAngle S.A)):=by
    simp only[physicalStrip_eq_angle_ray,hRA]
    simpa only[physicalStrip_eq_angle_ray] using hAL
  have hRB_L:Tendsto (fun t=>globalPhi d hd a (H (physicalStrip hd c (t,R.B)))) (𝓝[>] 0) (𝓝 (phaseAngle S.B)):=by
    simp only[physicalStrip_eq_angle_ray,hRB]
    simpa only[physicalStrip_eq_angle_ray] using hBL
  exact ⟨R,rfl,hRA,hRB,actual_oriented_hybrid_sector_material hc ha hK hKG isOpen_univ (subset_univ _)
    H.continuous.continuousOn H.injective.injOn (fun U hU _=>H.isOpenMap U hU) hImg R S hz hSz hRA_L hRB_L
    hv hne hC' ⟨hA'C',hC'B'⟩ hT hTI⟩

end GeneralMultibrot.ActualDLOrientedSectorRepresentative
