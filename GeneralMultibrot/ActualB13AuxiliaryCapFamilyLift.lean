/- Reconstructed all-channel continuation. No ambient deck identification:
   every transition uses an actual noncut tip in the same finite flower
   and local normalization of the two physical rays. Unverified. -/
module
public import GeneralMultibrot.ActualB13AuxiliaryScaledCapApproaches
public import GeneralMultibrot.ActualB13PhaseAngleNormalization
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualTubeSheetSelection
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 6500000
local notation "𝔻" => ball (0:ℂ) 1

/-- A finite sequence of literal raw caps in a true normalized disk.
The only assumption at intermediate joining vertices is the actual
noncut property of the full hole and the *same* disk endpoint. -/
structure RelativePhysicalCapFamily {d:ℕ}(hd:2≤d){c:ℂ}{Y K:Set ℂ}
    (A:FilledEnd Y K){b:ℂ}(D:DiskCoordinates A.D b)(p:ℂ→ℂ)(s:ℝ)(m:ℕ) where
  U:Fin m→ℝ
  V:Fin m→ℝ
  x:Fin m→ℂ
  y:Fin m→ℂ
  u:Fin m→ℂ
  v:Fin m→ℂ
  cap:Fin m→ℝ→ℂ
  xMem:∀i,x i∈K
  yMem:∀i,y i∈K
  uMem:∀i,u i∈𝔻
  vMem:∀i,v i∈𝔻
  uPin:∀i,p (u i)=D.ψ (A.H (x i))
  vPin:∀i,p (v i)=D.ψ (A.H (y i))
  leftRay:∀i,U i∈landingAngles d hd c (x i)
  rightRay:∀i,V i∈landingAngles d hd c (y i)
  capCont:∀i,ContinuousOn (cap i) (Icc 0 1)
  capMap:∀i,MapsTo (cap i) (Icc 0 1) 𝔻
  capStart:∀i,cap i 0=u i
  capEnd:∀i,cap i 1=v i
  capPhysical:∀i,∀t∈Ioo (0:ℝ) 1,A.Q (D.φ (p (cap i t)))=
    physicalStrip hd c (s*actualRayLoopPotential t,actualRayLoopAngle (U i) (V i) t)
  adjacent:∀i j:Fin m,i.val+1=j.val→
    y i=x j∧v i=u j∧IsPreconnected (K\{x j})

theorem actual_relative_physical_cap_family_lift {d m:ℕ}(hd:2≤d)(hm:0 < m)
    {c:ℂ}(hc:c∈multibrotSet d){Y K Z:Set ℂ}
    (A:FilledEnd Y K){b:ℂ}(D:DiskCoordinates A.D b)(hKG:K⊆filledJuliaSet d c)
    {p l:ℂ→ℂ}(hp:Univ Z p)(hZD:Z⊆𝔻)
    (Q:RingCoordinates 𝔻 (D.ψ '' A.C))(hQZ:𝔻\D.ψ '' A.C⊆Z)
    (hQo:IsOpen (𝔻\D.ψ '' A.C)){s:ℝ}(hs:0 < s)
    (C:RelativePhysicalCapFamily (c:=c) hd A D p s m)
    (L:RelativeOuterAccessLift p Q.P Q.h
      (D.ψ∘A.H∘landedPhysicalRay hd c (C.x ⟨0,hm⟩) (C.U ⟨0,hm⟩))
      (C.u ⟨0,hm⟩) l):
    ∀i:Fin m,
      (∀t∈Ioo (0:ℝ) 1,C.cap i t∈l '' S Q.h)∧
      RelativeOuterAccessLift p Q.P Q.h
        (D.ψ∘A.H∘landedPhysicalRay hd c (C.x i) (C.U i)) (C.u i) l∧
      RelativeOuterAccessLift p Q.P Q.h
        (D.ψ∘A.H∘landedPhysicalRay hd c (C.y i) (C.V i)) (C.v i) l:=by
  let g:=fun i:Fin m=>fun t:ℝ=>C.cap i (t/s)
  let k:=fun i:Fin m=>fun t:ℝ=>C.cap i (1-t/s)
  have hApproach (i:Fin m):ContinuousOn (g i) (Ioo 0 s)∧MapsTo (g i) (Ioo 0 s) 𝔻∧
      Tendsto (g i) (𝓝[>]0) (𝓝 (C.u i))∧
      (∀ᶠ t in 𝓝[>]0,g i t∈𝔻∧A.Q (D.φ (p (g i t)))=physicalStrip hd c (t,C.U i))∧
      ContinuousOn (k i) (Ioo 0 s)∧MapsTo (k i) (Ioo 0 s) 𝔻∧
      Tendsto (k i) (𝓝[>]0) (𝓝 (C.v i))∧
      (∀ᶠ t in 𝓝[>]0,k i t∈𝔻∧A.Q (D.φ (p (k i t)))=physicalStrip hd c (t,C.V i)):=by
    simpa[g,k,C.capStart,C.capEnd,Function.comp_apply] using
      actual_scaled_cap_endpoint_approaches hd hs (F:=A.Q∘D.φ∘p)
        (C.capCont i) (C.capMap i) (C.capPhysical i)
  have hAvoid (i:Fin m)(t:ℝ)(ht:t∈Ioo (0:ℝ) 1):p (C.cap i t)∈𝔻\D.ψ '' A.C:=by
    apply actual_auxiliary_filled_cap_avoid hd A D hKG hp hZD (C.capMap i (Ioo_subset_Icc_self ht))
    rw[C.capPhysical _ _ ht,physicalStrip_green hd hc (mul_pos hs (actualRayLoopPotential_mem ht).1)]
    exact mul_pos hs (actualRayLoopPotential_mem ht).1
  have hL (i:Fin m)(hSeed:∀ᶠ t in 𝓝[>]0,g i t∈l '' S Q.h):
      ∀t∈Ioo (0:ℝ) 1,C.cap i t∈l '' S Q.h:=by
    obtain ⟨t,ht,hT⟩:=((eventually_mem_set.mpr (Ioo_mem_nhdsGT hs)).and hSeed).exists
    obtain ⟨z,hz,hze⟩:=hT
    have ht':t/s∈Ioo (0:ℝ) 1:=⟨div_pos ht.1 hs,(div_lt_one hs).2 ht.2⟩
    exact actual_same_outer_lift_along_path hp Q hQZ L.holo L.maps L.proj isPreconnected_Ioo
      ((C.capCont i).mono Ioo_subset_Icc_self) ((C.capMap i).mono_left Ioo_subset_Icc_self)
      (hAvoid i) ht' hz hze.symm
  have hR (i:Fin m)(hAll:∀t∈Ioo (0:ℝ) 1,C.cap i t∈l '' S Q.h):
      ∀ᶠ t in 𝓝[>]0,k i t∈l '' S Q.h:=by
    filter_upwards[Ioo_mem_nhdsGT hs] with t ht
    exact hAll _ ⟨sub_pos.2 ((div_lt_one hs).2 ht.2),sub_lt_self _ (div_pos ht.1 hs)⟩
  have hAll:∀n:ℕ,∀hn:n < m,∀t∈Ioo (0:ℝ) 1,C.cap ⟨n,hn⟩ t∈l '' S Q.h:=by
    intro n
    induction n with
    | zero =>
      intro hn
      obtain ⟨_,_,hL₀,hR₀,_,_,_,_⟩:=hApproach ⟨0,hn⟩
      exact hL _ (actual_relative_same_ray_seed hd hc A D (C.xMem _) hp hZD Q
        (C.leftRay _) (C.uMem _) (C.uPin _) L hL₀ hR₀)
    | succ n ih =>
      intro hn
      have hnm:n < m:=by omega
      let i:Fin m:=⟨n,hnm⟩
      let j:Fin m:=⟨n+1,hn⟩
      have hI:∀t∈Ioo (0:ℝ) 1,C.cap i t∈l '' S Q.h:=ih hnm
      obtain ⟨hy,hv,hNC⟩:=C.adjacent i j rfl
      obtain ⟨_,_,_,_,hKc,hKm,hKLim,hKPhys⟩:=hApproach i
      obtain ⟨_,_,hGLim,hGPhys,_,_,_,_⟩:=hApproach j
      have hKLim':Tendsto (k i) (𝓝[>]0) (𝓝 (C.u j)):=hv ▸ hKLim
      have hRay:C.V i∈landingAngles d hd c (C.x j):=hy ▸ C.rightRay i
      by_cases hPhase:phaseAngle (C.V i)=phaseAngle (C.U j)
      · have hEqRay:landedPhysicalRay hd c (C.x j) (C.V i)=landedPhysicalRay hd c (C.x j) (C.U j):=by
          obtain ⟨r,hr⟩:=phaseAngle_eq_iff.1 hPhase
          funext t
          by_cases ht:t=0
          · simp[ht,landedPhysicalRay]
          · simp only[landedPhysicalRay,ht,if_false,hr,physical_turn]
        have hPrior:=actual_relative_true_ray_of_component hd hc A D (C.xMem j) hp hZD Q hQZ hQo
          L.holo L.maps L.proj hRay (C.uMem j) (C.uPin j) hs hKc hKm hKLim' hKPhys (hR i hI)
        rw[hEqRay] at hPrior
        exact hL j (actual_relative_same_ray_seed hd hc A D (C.xMem j) hp hZD Q (C.leftRay j)
          (C.uMem j) (C.uPin j) hPrior hGLim hGPhys)
      · obtain ⟨r,hr₁,hr₂⟩:=actual_distinct_phase_one_turn hPhase
        have hRay':C.U j+r∈landingAngles d hd c (C.x j):=landingAngles_add_int (C.leftRay j) r
        have hPhys':∀ᶠ t in 𝓝[>]0,g j t∈𝔻∧A.Q (D.φ (p (g j t)))=
            physicalStrip hd c (t,C.U j+r):=by
          filter_upwards[hGPhys] with t ht
          rw[physical_turn]
          exact ht
        have hBridge:=actual_auxiliary_normalized_noncut_bridge hd hc A D hKG (C.xMem j) hNC
          hr₁ hr₂ hRay hRay' hp hZD (C.uMem j) (C.uPin j)
          hKLim' hGLim hKPhys hPhys'
        exact hL j (actual_outer_relative_access_same_lift_of_local_bridge hp Q hQZ
          L.holo L.maps L.proj (C.uMem j) hKLim' hGLim (hR i hI) hBridge)

  intro i
  have hI:=hAll i.val i.isLt
  have hG:∀ᶠ t in 𝓝[>]0,g i t∈l '' S Q.h:=by
    filter_upwards[Ioo_mem_nhdsGT hs] with t ht
    exact hI _ ⟨div_pos ht.1 hs,(div_lt_one hs).2 ht.2⟩
  obtain ⟨hgc,hgm,hgl,hgp,hkc,hkm,hkl,hkp⟩:=hApproach i
  exact ⟨hI,actual_relative_true_ray_of_component hd hc A D (C.xMem i) hp hZD Q hQZ hQo
    L.holo L.maps L.proj (C.leftRay i) (C.uMem i) (C.uPin i) hs hgc hgm hgl hgp hG,
    actual_relative_true_ray_of_component hd hc A D (C.yMem i) hp hZD Q hQZ hQo
    L.holo L.maps L.proj (C.rightRay i) (C.vMem i) (C.vPin i) hs hkc hkm hkl hkp (hR i hI)⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
