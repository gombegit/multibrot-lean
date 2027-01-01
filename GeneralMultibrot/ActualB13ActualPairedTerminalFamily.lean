/- Choose the SAME finite family of actual terminal connectors
in the two normalized physical towers by transporting only
their true corresponding original open cells. Every actual
flower is contained in its chosen image cell, and that cell
has exactly its own finite positive orbit mark. The compact
source path trace is retained to be fixed by the later common
normalized QC patch and exterior deck twist. -/
module
public import GeneralMultibrot.ActualB13PairedTerminalOriginalCells
public import GeneralMultibrot.ActualB13ModelTowerOldCellSlit
public import GeneralMultibrot.ActualB13SelectedModelOrbitTransfer
@[expose] public section
noncomputable section
open Set Topology Filter Metric Function Complex
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualReturnDiskNormalForm GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualCommonMarkedInversePhaseSets
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualPhaseABoundedMetricTower GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualB13LandedPathClass
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3800000
local notation "I₁"=>Icc (0:ℝ) 1

theorem actual_paired_terminal_family_from_original_cells {d N:ℕ}(hd:2≤d)(hN:0<N)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    (A:TrackedReturn d hd a N)(B:TrackedReturn d hd b N)
    (Ca:ModelChart A)(Cb:ModelChart B)(Ja Jb Q:ℂ≃ₜℂ)
    (hJa:∀z,Ja z=Ca.J z)(hJb:∀z,Jb z=Cb.J z)
    {bound:ℕ}{Ba Bb:ℝ}
    (Ta:Tower hd Ca.a bound Ba)(Tb:Tower hd Cb.a bound Bb)(n:ℕ)
    (hp:Ta.p (n+1)=Tb.p (n+1))
    {ι κ:Type}[Finite ι][Finite κ]
    (Ma:TrueFiniteRelativeMarks A Ca ι)(Mb:TrueFiniteRelativeMarks B Cb κ)
    (hι:Nonempty ι)(hκ:Nonempty κ)
    (hPh:range Ma.phase=range Mb.phase)
    (hMa:range Ma.qa=⋃x∈marks d Ca.a Ta.p₀ Ta.q Ta.y Ta.X₀ (n+1),phases d hd Ca.a x)
    (hMb:range Mb.qa=⋃x∈marks d Cb.a Tb.p₀ Tb.q Tb.y Tb.X₀ (n+1),phases d hd Cb.a x)
    (hMark:∀j∈Icc (1:ℕ) (Ta.p (n+1)),Q (criticalOrbit d a (N*j))=criticalOrbit d b (N*j))
    {R r:ℝ}(hR:0<R)(hr:R≤r)
    (hHigh:∀u:ℂ,‖u‖=1→∀t≥R,Q (rayPt (fun p=>globalChi d hd p.1 p.2) a u t)=
      rayPt (fun p=>globalChi d hd p.1 p.2) b u t)
    (hRay:∀u∈range Ma.phase,∀t:ℝ,0<t→Q (rayPt (fun p=>globalChi d hd p.1 p.2) a u t)=
      rayPt (fun p=>globalChi d hd p.1 p.2) b u t):
    let M:=Ta.p (n+1)
    let F₀:=Ja.symm.trans (Q.trans Jb)
    ∃C D:Fin M→Set ℂ,∃z:Fin M→ℂ,∃Dchart:∀i,DiskCoordinates (D i) (z i),
      (∀i,z i∈D i)∧(∀i,Jb (z i)=criticalOrbit d Cb.a (i.val+1))∧
      (∀i,F₀ '' C i=Jb '' D i)∧
      (∀i,(Jb '' D i)∩finitePostcritical d Cb.a M⊆{Jb (z i)})∧
      ∃g h:ℝ→ℂ,
        LandedPath (horizonPunctures d Ca.a M)ᶜ ((Ta.cell (n+2)).y) (criticalOrbit d Ca.a 1) g∧
        LandedPath (horizonPunctures d Cb.a M)ᶜ ((Tb.cell (n+2)).y) (criticalOrbit d Cb.a 1) h∧
        (∀i:Fin M,MapsTo ((criticalIter d Ca.a)^[i.val]∘g) I₁ (C i))∧
        (∀i:Fin M,MapsTo ((criticalIter d Cb.a)^[i.val]∘h) I₁ (Jb '' D i))∧
        (∀i:Fin M,MapsTo ((criticalIter d Ca.a)^[i.val]∘g) I₁ (towerTerminalCell Ta (n+1) i))∧
        (∀i:Fin M,MapsTo ((criticalIter d Cb.a)^[i.val]∘h) I₁ (towerTerminalCell Tb (n+1) (Fin.cast hp i)))∧
        (∀i,C i⊆Ja '' {z|greenPotential d a z<r})∧(∀i,D i⊆{z|greenPotential d b z<r})∧
        ∃Extra:Set ℂ,IsCompact Extra∧
          ∀i:Fin M,((criticalIter d Ca.a)^[i.val]∘g) '' I₁⊆Extra:=by
  classical
  intro M F₀
  have hIa:Ja '' littleFill A.L=filledJuliaSet d Ca.a:=by simpa only[hJa] using Ca.Img
  have hIb:Jb '' littleFill B.L=filledJuliaSet d Cb.a:=by simpa only[hJb] using Cb.Img
  have hA0:Ja 0=0:=(hJa 0).trans Ca.J0
  have hB0:Jb 0=0:=(hJb 0).trans Cb.J0
  have hAConj:∀w∈Ca.V0,Ja ((criticalIter d a)^[N] w)=criticalIter d Ca.a (Ja w):=by
    intro w hw;simpa only[hJa] using Ca.Conj w hw
  have hBConj:∀w∈Cb.V0,Jb ((criticalIter d b)^[N] w)=criticalIter d Cb.a (Jb w):=by
    intro w hw;simpa only[hJb] using Cb.Conj w hw
  have hMa':=actual_model_selected_orbit_identity A.L Ja A.h0 hA0 Ca.KV hAConj
  have hMb':=actual_model_selected_orbit_identity B.L Jb B.h0 hB0 Cb.KV hBConj
  let x:Fin M→ℂ:=fun i=>criticalOrbit d a (N*(i.val+1))
  let y:Fin M→ℂ:=fun i=>criticalOrbit d b (N*(i.val+1))
  have hx(i:Fin M):x i∈littleFill A.L:=by
    have H:MapsTo ((criticalIter d a)^[N]) (littleFill A.L) (littleFill A.L):=fun _ hw=>littleFill_return_invariant A.L hw
    simpa[x,criticalOrbit,Function.iterate_mul] using H.iterate (i.val+1) A.h0
  have hy(i:Fin M):y i∈littleFill B.L:=by
    have H:MapsTo ((criticalIter d b)^[N]) (littleFill B.L) (littleFill B.L):=fun _ hw=>littleFill_return_invariant B.L hw
    simpa[y,criticalOrbit,Function.iterate_mul] using H.iterate (i.val+1) B.h0
  have hAx(i:Fin M):Ca.J (x i)=criticalOrbit d Ca.a (i.val+1):=(hJa _).symm.trans (hMa' _)
  have hBy(i:Fin M):Cb.J (y i)=criticalOrbit d Cb.a (i.val+1):=(hJb _).symm.trans (hMb' _)
  have hxy(i:Fin M):Q (x i)=y i:=hMark _ ⟨by omega,by have:=i.isLt;omega⟩
  let iB:Fin M→Fin (Tb.p (n+1)):=Fin.cast hp
  have hEach(i:Fin M):∃U V:Set ℂ,
      Ta.K (n+1) i⊆U∧Tb.K (n+1) (iB i)⊆Jb '' V∧IsOpen U∧IsOpen (Jb '' V)∧
      y i∈V∧Nonempty (DiskCoordinates V (y i))∧F₀ '' U=Jb '' V∧
      (Jb '' V)∩finitePostcritical d Cb.a M⊆{Jb (y i)}∧
      U⊆Ja '' {z|greenPotential d a z<r}∧V⊆{z|greenPotential d b z<r}:=by
    obtain ⟨hX,hKA,_⟩:=actual_tower_terminal_model_slit Ta Ca.ha (n+1) i hMa
    obtain ⟨hY,hKB,hS⟩:=actual_tower_terminal_model_slit Tb Cb.ha (n+1) (iB i) hMb
    have hX':Ca.J (x i)∈puzzleRegion hd Ca.a (range Ma.qa) 1:=by rwa[hAx]
    have hY':Cb.J (y i)∈puzzleRegion hd Cb.a (range Mb.qa) 1:=by simpa only[iB,hBy,Fin.val_cast] using hY
    have hKA':Ta.K (n+1) i⊆connectedComponentIn (puzzleRegion hd Ca.a (range Ma.qa) 1) (Ca.J (x i)):=by rwa[hAx]
    have hKB':Tb.K (n+1) (iB i)⊆connectedComponentIn (puzzleRegion hd Cb.a (range Mb.qa) 1) (Cb.J (y i)):=by
      simpa only[iB,hBy,Fin.val_cast] using hKB
    have hS':connectedComponentIn (puzzleRegion hd Cb.a (range Mb.qa) 1) (Cb.J (y i))∩finitePostcritical d Cb.a M⊆{Cb.J (y i)}:=by
      rw [hBy, congrArg (finitePostcritical d Cb.a) (show M=Tb.p (n+1) from hp)]
      simpa only[iB,Fin.val_cast,hBy] using hS.le
    have hP:finitePostcritical d Cb.a M⊆filledJuliaSet d Cb.a:=
      (finitePostcritical_subset_positive d Cb.a M).trans (actual_positive_postcritical_in_filled hd Cb.ha.1)
    exact actual_paired_terminal_original_cells hd hN ha hb A B Ca Cb Ja Jb Q hJa hJb Ma Mb hι hκ hPh
      hR hr one_pos one_pos hHigh hRay (hx i) (hy i) (hxy i) hX' hY'
      (actual_tower_terminal_flower_subset_filled Ta (n+1) i)
      (actual_tower_terminal_flower_subset_filled Tb (n+1) (iB i)) hKA' hKB' hP hS'
  choose C D hKA hKB hCo hDo hY hDisk hCell hSingle hLowA hLowB using hEach
  let Dchart:∀i:Fin M,DiskCoordinates (D i) (y i):=fun i=>Classical.choice (hDisk i)
  let Wb:Fin (Tb.p (n+1))→Set ℂ:=fun j=>Jb '' D (Fin.cast hp.symm j)
  have hWo(j:Fin (Tb.p (n+1))):IsOpen (Wb j):=hDo _
  have hWB(j:Fin (Tb.p (n+1))):Tb.K (n+1) j⊆Wb j:=by
    simpa[Wb,iB] using hKB (Fin.cast hp.symm j)
  obtain ⟨g,hg,hgC⟩:=actual_tower_terminal_connector Ta Ca.ha n C hCo hKA
  obtain ⟨h,hh,hhD⟩:=actual_tower_terminal_connector Tb Cb.ha n Wb hWo hWB
  have hh':LandedPath (horizonPunctures d Cb.a M)ᶜ ((Tb.cell (n+2)).y) (criticalOrbit d Cb.a 1) h:=by
    rwa[show M=Tb.p (n+1) from hp]
  have hG(i:Fin M):MapsTo ((criticalIter d Ca.a)^[i.val]∘g) I₁ (C i):=
    (hgC i).mono_right inter_subset_left
  have hH(i:Fin M):MapsTo ((criticalIter d Cb.a)^[i.val]∘h) I₁ (Jb '' D i):=by
    simpa[Wb,iB] using (hhD (iB i)).mono_right inter_subset_left
  let Extra:=⋃i:Fin M,((criticalIter d Ca.a)^[i.val]∘g) '' I₁
  have hf:Continuous (criticalIter d Ca.a):=continuous_id.pow d |>.add continuous_const
  have hExtra:IsCompact Extra:=isCompact_iUnion fun i=>isCompact_Icc.image_of_continuousOn
    ((hf.iterate _).comp_continuousOn hg.1)
  exact ⟨C,D,y,Dchart,hY,fun i=>hMb' (i.val+1),hCell,hSingle,g,h,hg,hh',hG,hH,fun i=>(hgC i).mono_right inter_subset_right,
    fun i=>by simpa only[iB,Fin.val_cast] using (hhD (iB i)).mono_right inter_subset_right,
    hLowA,hLowB,Extra,hExtra,
    fun i=>subset_iUnion (fun j:Fin M=>((criticalIter d Ca.a)^[j.val]∘g) '' I₁) i⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
