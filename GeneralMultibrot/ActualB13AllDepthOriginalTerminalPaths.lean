/- One actual original Q, with every earlier complete original
dictionary included by the true accumulated old-phase grid,
produces actual terminal path packets for ALL selected depths.
Each chosen connector lies in the intersection of the true
transported original low cell and the already fixed model
terminal cell. The full union of literal forward traces is
inside a fixed original Green<=1 cap, independent of horizon. -/
module
public import GeneralMultibrot.ActualB13ActualPairedTerminalFamily
public import GeneralMultibrot.ActualB13OriginalGridWithAllOldPhases
public import GeneralMultibrot.ActualB13UniformPhysicalPatchCompact
@[expose] public section
noncomputable section
open Set Topology Filter Function Complex
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualReturnDiskNormalForm GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualCommonMarkedInversePhaseSets
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualPhaseABoundedMetricTower GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualB13LandedPathClass
open GeneralMultibrot.ActualAKLSMarkedRayLift
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3000000
local notation "I₁"=>Icc (0:ℝ) 1

structure OriginalTerminalAt {d:ℕ}{hd:2≤d}{a b a₀ b₀:ℂ}{bound:ℕ}{Ba Bb:ℝ}
    (Ta:Tower hd a₀ bound Ba)(Tb:Tower hd b₀ bound Bb)
    (Ja Jb Q:ℂ≃ₜℂ)(n:ℕ)(hp:Ta.p (n+1)=Tb.p (n+1))(r:ℝ) where
  U:Fin (Ta.p (n+1))→Set ℂ
  V:Fin (Ta.p (n+1))→Set ℂ
  z:Fin (Ta.p (n+1))→ℂ
  Dchart:∀i,DiskCoordinates (V i) (z i)
  hz:∀i,z i∈V i
  mark:∀i,Jb (z i)=criticalOrbit d b₀ (i.val+1)
  cell:∀i,(Ja.symm.trans (Q.trans Jb)) '' U i=Jb '' V i
  sole:∀i,(Jb '' V i)∩finitePostcritical d b₀ (Ta.p (n+1))⊆{Jb (z i)}
  g:ℝ→ℂ
  h:ℝ→ℂ
  properG:LandedPath (horizonPunctures d a₀ (Ta.p (n+1)))ᶜ ((Ta.cell (n+2)).y) (criticalOrbit d a₀ 1) g
  properH:LandedPath (horizonPunctures d b₀ (Ta.p (n+1)))ᶜ ((Tb.cell (n+2)).y) (criticalOrbit d b₀ 1) h
  pathG:∀i:Fin (Ta.p (n+1)),MapsTo ((criticalIter d a₀)^[i.val]∘g) I₁ (U i)
  pathH:∀i:Fin (Ta.p (n+1)),MapsTo ((criticalIter d b₀)^[i.val]∘h) I₁ (Jb '' V i)
  fixedG:∀i:Fin (Ta.p (n+1)),MapsTo ((criticalIter d a₀)^[i.val]∘g) I₁ (towerTerminalCell Ta (n+1) i)
  fixedH:∀i:Fin (Ta.p (n+1)),MapsTo ((criticalIter d b₀)^[i.val]∘h) I₁ (towerTerminalCell Tb (n+1) (Fin.cast hp i))
  lowA:∀i,U i⊆Ja '' {z|greenPotential d a z<r}
  lowB:∀i,V i⊆{z|greenPotential d b z<r}

theorem actual_all_depth_terminal_paths_same_Q {d N M:ℕ}(hd:2≤d)(hN:0<N)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    (A:TrackedReturn d hd a N)(B:TrackedReturn d hd b N)
    (Ca:ModelChart A)(Cb:ModelChart B)(Ja Jb Q:ℂ≃ₜℂ)
    (hJa:∀z,Ja z=Ca.J z)(hJb:∀z,Jb z=Cb.J z)
    {bound:ℕ}{Ba Bb:ℝ}(Ta:Tower hd Ca.a bound Ba)(Tb:Tower hd Cb.a bound Bb)
    {ι:Type}[Finite ι](n:ι→ℕ)
    (hp:∀j,Ta.p (n j+1)=Tb.p (n j+1))(hPM:∀j,Ta.p (n j+1)≤M)
    (κ «λ»:ι→Type)(hκ:∀j,Finite (κ j))(hLambdaArg:∀j,Finite («λ» j))
    (Ma:∀j,TrueFiniteRelativeMarks A Ca (κ j))(Mb:∀j,TrueFiniteRelativeMarks B Cb («λ» j))
    (hκn:∀j,Nonempty (κ j))(hLambdaArgn:∀j,Nonempty («λ» j))
    (hPh:∀j,range (Ma j).phase=range (Mb j).phase)
    (hMa:∀j,range (Ma j).qa=⋃x∈marks d Ca.a Ta.p₀ Ta.q Ta.y Ta.X₀ (n j+1),phases d hd Ca.a x)
    (hMb:∀j,range (Mb j).qa=⋃x∈marks d Cb.a Tb.p₀ Tb.q Tb.y Tb.X₀ (n j+1),phases d hd Cb.a x)
    (hMark:∀k∈Icc (1:ℕ) M,Q (criticalOrbit d a (N*k))=criticalOrbit d b (N*k))
    {r:ℝ}(hr:0<r)(hr1:r≤1)
    (hHigh:∀u:ℂ,‖u‖=1→∀t≥r,Q (rayPt (fun p=>globalChi d hd p.1 p.2) a u t)=
      rayPt (fun p=>globalChi d hd p.1 p.2) b u t)
    (hRay:∀j,exactRayMark d hd a b (range (Ma j).phase) Q):
    ∃P:∀j,OriginalTerminalAt (a:=a) (b:=b) Ta Tb Ja Jb Q (n j) (hp j) r,
      let Extra:=⋃j:ι,⋃i:Fin (Ta.p (n j+1)),((criticalIter d Ca.a)^[i.val]∘(P j).g) '' I₁
      IsCompact Extra∧Extra⊆Ja '' physicalGreenCap d a 1:=by
  classical
  have hEach(j:ι):Nonempty (OriginalTerminalAt (a:=a) (b:=b) Ta Tb Ja Jb Q (n j) (hp j) r):=by
    letI:Finite (κ j):=hκ j
    letI:Finite («λ» j):=hLambdaArg j
    have hMk:∀k∈Icc (1:ℕ) (Ta.p (n j+1)),Q (criticalOrbit d a (N*k))=criticalOrbit d b (N*k):=
      fun k hk=>hMark k ⟨hk.1,hk.2.trans (hPM j)⟩
    obtain ⟨U,V,z,D,hz,hZ,hCell,hSingle,g,h,hg,hh,hG,hH,hGa,hHb,hLowA,hLowB,_⟩:=
      actual_paired_terminal_family_from_original_cells hd hN ha hb A B Ca Cb Ja Jb Q hJa hJb
        Ta Tb (n j) (hp j) (Ma j) (Mb j) (hκn j) (hLambdaArgn j) (hPh j) (hMa j) (hMb j)
        hMk hr le_rfl hHigh (hRay j)
    exact ⟨⟨U,V,z,D,hz,hZ,hCell,hSingle,g,h,hg,hh,hG,hH,hGa,hHb,hLowA,hLowB⟩⟩
  let P:∀j,OriginalTerminalAt (a:=a) (b:=b) Ta Tb Ja Jb Q (n j) (hp j) r:=fun j=>Classical.choice (hEach j)
  refine ⟨P,?_,?_⟩
  · have hf:Continuous (criticalIter d Ca.a):=continuous_id.pow d |>.add continuous_const
    exact isCompact_iUnion fun j=>isCompact_iUnion fun i=>isCompact_Icc.image_of_continuousOn
      ((hf.iterate i.val).comp_continuousOn (P j).properG.1)
  · intro z hz
    obtain ⟨j,hj⟩:=mem_iUnion.1 hz
    obtain ⟨i,hi⟩:=mem_iUnion.1 hj
    obtain ⟨s,hs,rfl⟩:=hi
    obtain ⟨w,hw,he⟩:=(P j).lowA i ((P j).pathG i hs)
    exact ⟨w,hw.le.trans hr1,he⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
