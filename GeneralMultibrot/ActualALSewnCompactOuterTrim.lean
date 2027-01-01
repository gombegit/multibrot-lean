/- Choose the physical outer trim only AFTER every prescribed compact
   inner buffer and support has been fixed. The retraction is literally
   stationary on that compact union. -/
module
public import GeneralMultibrot.ActualALOuterFixedRetraction
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.ActualALOuterFunnelContour
open GeneralMultibrot.ActualALOuterFixedRetraction
namespace GeneralMultibrot.ActualALSewnCompactOuterTrim
set_option maxHeartbeats 3000000
variable {U Y Z W:Set ℂ}{P:ℂ→ℂ}{h ε:ℝ}

theorem actual_prescribed_compact_outer_trim
    (hU:IsOpen U)(hUs:IsSimplyConnected U)(hY:Y⊆U)
    (A:AF Y (outerF U) P h)(hH:0<h)(hε:0<ε)
    (hInj:∀z∈S h,∀w∈S h,z.im<ε→w.im<ε→P z=P w→∃n:ℤ,w=z+n)
    (hW:IsCompact W)(hWU:W⊆U)(hZ:Z⊆W)(hZY:Disjoint Z Y):
    ∃r R:ℝ,0<r∧2*r<R∧R<h∧R<ε∧
      ∃V:Set ℂ,TauCeti.IsJordanDomain V∧closure V⊆U∧W⊆V∧
        U\closure V=P '' S r∧
        frontier V=(fun t:ℝ=>P ((t:ℂ)+(r:ℂ)*Complex.I)) '' Icc 0 1∧
        Disjoint W (P '' S R)∧
        ∃T:C(unitInterval×↥(U\Z),↥(U\Z)),
          (∀x,T (0,x)=x)∧(∀x,(T (1,x):ℂ)∈V)∧
          (∀s (x:↥(U\Z)),(x:ℂ)∈V→(T (s,x):ℂ)∈V)∧
          (∀s (x:↥(U\Z)),(x:ℂ)∉P '' S R→T (s,x)=x)∧
          ∀s (x:↥(U\Z)),(x:ℂ)∈P '' S R→(T (s,x):ℂ)∈P '' S R:=by
  obtain ⟨δ,hδ,hLow⟩:=A.low Wᶜ ⟨W,hWU,hW,subset_rfl⟩
  let m:=min δ (min h ε)
  have hm:0<m:=lt_min hδ (lt_min hH hε)
  let r:=m/4
  let R:=3*r
  have hr:0<r:=by dsimp[r];positivity
  have hrR:2*r<R:=by dsimp[R];linarith
  have hRm:R<m:=by dsimp[R,r];linarith
  have hRh:R<h:=hRm.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hRε:R<ε:=hRm.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hRδ:R<δ:=hRm.trans_le (min_le_left _ _)
  have hrh:r<h:=by linarith
  have hrε:r<ε:=by linarith
  have h2h:2*r<h:=hrR.trans hRh
  have h2ε:2*r<ε:=hrR.trans hRε
  obtain ⟨V,hV,hVU,hVe,hVFr⟩:=actual_outer_funnel_contour hU hUs hY A hr hrh hrε hInj
  obtain ⟨V₂,hV₂,hV₂U,hV₂e,hV₂Fr⟩:=actual_outer_funnel_contour hU hUs hY A (by linarith:0<2*r) h2h h2ε hInj
  obtain ⟨V₃,hV₃,hV₃U,hV₃e,_⟩:=actual_outer_funnel_contour hU hUs hY A (by linarith:0<R) hRh hRε hInj
  have hDis:Disjoint W (P '' S R):=by
    refine Set.disjoint_left.2 ?_
    intro w hw hw'
    obtain ⟨z,hz,rfl⟩:=hw'
    exact (hLow z ⟨hz.1,hz.2.trans hRh⟩ (hz.2.trans hRδ)) hw
  have hWV:W⊆V:=by
    intro w hw
    have hcl:w∈closure V:=by
      by_contra hn
      have hL:w∈P '' S r:=hVe ▸ (show w∈U\closure V from ⟨hWU hw,hn⟩)
      exact Set.disjoint_left.1 hDis hw (image_mono (show S r⊆S R from fun z hz=>⟨hz.1,by linarith [hz.2]⟩) hL)
    by_contra hn
    have hf:w∈frontier V:=hV.isOpen.frontier_eq.symm ▸ ⟨hcl,hn⟩
    rw[hVFr] at hf
    obtain ⟨t,ht,rfl⟩:=hf
    exact Set.disjoint_left.1 hDis hw ⟨(t:ℂ)+(r:ℂ)*Complex.I,by simp [S,hr,show r<R by linarith],rfl⟩
  have hFib:∀z∈S R,∀w∈S R,P z=P w→∃n:ℤ,w=z+n:=by
    intro z hz w hw he
    exact hInj z ⟨hz.1,hz.2.trans hRh⟩ w ⟨hw.1,hw.2.trans hRh⟩
      (hz.2.trans hRε) (hw.2.trans hRε) he
  have hZ':Z⊆U\Y:=fun z hz=>⟨hWU (hZ hz),fun hy=>Set.disjoint_left.1 hZY hz hy⟩
  obtain ⟨T,h0,h1,hPres,hFix,hStay⟩:=
    actual_outer_punctured_fixed_retraction A hY hr hrR hRh hFib hV₃ hV₂ hV
      hV₃U hV₃e hV₂e hVe hV₂Fr hVFr hZ'
  exact ⟨r,R,hr,hrR,hRh,hRε,V,hV,hVU,hWV,hVe,hVFr,hDis,T,h0,h1,hPres,hFix,hStay⟩

end GeneralMultibrot.ActualALSewnCompactOuterTrim
