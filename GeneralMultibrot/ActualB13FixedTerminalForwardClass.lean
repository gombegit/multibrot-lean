/- The Side terminal connectors are fixed once, BEFORE any
comparison horizon. When a true original Q gives smaller
transported terminal collars, choose another actual connector
in their intersection with the SAME fixed model terminal cells.
The two connectors have the same proper landed class at each
actual forward mark: use the specific one-puncture radial
landing homotopy in the disk chart, not simple connectivity
of the punctured cell. Thus Cmp does not rechoose Side.E. -/
module
public import GeneralMultibrot.ActualB13ActualOldCellsCmp
public import GeneralMultibrot.ActualB13TopologicalMarkedDiskClass
public import GeneralMultibrot.ActualB13HighArmForwardFamily
public import GeneralMultibrot.ActualB13LandedPrefixCmp
@[expose] public section
noncomputable section
open Set Topology Filter Metric Function Complex
open GeneralMultibrot GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualPhaseABoundedMetricTower GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualB13LandedPathClass GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2600000
local notation "I₁"=>Icc (0:ℝ) 1
local notation "I₀"=>Ico (0:ℝ) 1
local notation "cat"=>ActualB13LandedPathClass.join

theorem actual_forward_connector_landed_in_single_cell {d M:ℕ}{c x:ℂ}
    {g:ℝ→ℂ}(G:LandedPath (horizonPunctures d c M)ᶜ x (criticalOrbit d c 1) g)
    (i:Fin M){U:Set ℂ}(hCell:MapsTo ((criticalIter d c)^[i.val]∘g) I₁ U):
    LandedPath (U\{criticalOrbit d c (i.val+1)}) ((criticalIter d c)^[i.val] x)
      (criticalOrbit d c (i.val+1)) ((criticalIter d c)^[i.val]∘g):=by
  have hf:Continuous (criticalIter d c):=continuous_id.pow d |>.add continuous_const
  refine ⟨(hf.iterate _).comp_continuousOn G.1,?_,by simp[G.2.2.1],?_⟩
  · intro t ht
    refine ⟨hCell (landed_sub ht),?_⟩
    intro he
    have hNo:=horizonPunctures_iff.1 (G.2.1 ht) i.val i.isLt
    apply hNo
    exact ⟨i.val+1,⟨by omega,by have:=i.isLt;omega⟩,(mem_singleton_iff.1 he).symm⟩
  · change (criticalIter d c)^[i.val] (g 1)=criticalOrbit d c (i.val+1)
    rw[G.2.2.2]
    simp[criticalOrbit,←iterate_add_apply]

theorem actual_fixed_terminal_forward_class {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B)(hc:c∈RepellingInfinite d)(n:ℕ)
    {g h:ℝ→ℂ}
    (G:LandedPath (horizonPunctures d c (T.p (n+1)))ᶜ ((T.cell (n+2)).y) (criticalOrbit d c 1) g)
    (H:LandedPath (horizonPunctures d c (T.p (n+1)))ᶜ ((T.cell (n+2)).y) (criticalOrbit d c 1) h)
    (hG:∀i:Fin (T.p (n+1)),MapsTo ((criticalIter d c)^[i.val]∘g) I₁ (towerTerminalCell T (n+1) i))
    (hH:∀i:Fin (T.p (n+1)),MapsTo ((criticalIter d c)^[i.val]∘h) I₁ (towerTerminalCell T (n+1) i)):
    ∀i:Fin (T.p (n+1)),Lnd (finitePostcritical d c (T.p (n+1)))ᶜ
      ((criticalIter d c)^[i.val]∘g) ((criticalIter d c)^[i.val]∘h):=by
  intro i
  obtain ⟨D⟩:=actual_tower_terminal_cell_disk T hc (n+1) i
  have hb:=actual_tower_terminal_flower_in_cell T hc (n+1) i
    (actual_tower_prefix_point_mem_own_flower T (n+1) i)
  have hSingle:=actual_tower_terminal_cell_sole_prefix T hc (n+1) i
  have G':=actual_forward_connector_landed_in_single_cell G i (hG i)
  have H':=actual_forward_connector_landed_in_single_cell H i (hH i)
  exact actual_transported_one_mark_disk_class D hb (Homeomorph.refl ℂ)
    (by simpa using hSingle.le) (by simpa using G') (by simpa using H')

theorem actual_fixed_E_class_from_terminal_class {d M:ℕ}(hd:2≤d){c x:ℂ}
    (hc:c∈RepellingInfinite d){m n:ℕ}(hn:0<n)
    (hPer:(criticalIter d c)^[n] ((criticalIter d c)^[m] x)=(criticalIter d c)^[m] x)
    {H A₀ A:ℝ}(hH:0<H)(hA:A∈landingAngles d hd c x)
    {g h:ℝ→ℂ}(G:LandedPath (horizonPunctures d c M)ᶜ x (criticalOrbit d c 1) g)
    (G':LandedPath (horizonPunctures d c M)ᶜ x (criticalOrbit d c 1) h)
    (hClass:∀i:Fin M,Lnd (finitePostcritical d c M)ᶜ
      ((criticalIter d c)^[i.val]∘g) ((criticalIter d c)^[i.val]∘h)):
    ∀j∈Icc (1:ℕ) M,Lnd (finitePostcritical d c M)ᶜ
      (forwardAccess d c (cat (highPhysicalArm hd c x H A₀ A) g) j)
      (forwardAccess d c (cat (highPhysicalArm hd c x H A₀ A) h) j):=by
  intro j hj
  let i:Fin M:=⟨j-1,by have:=hj.1;have:=hj.2;omega⟩
  have hR:=actual_high_arm_horizon_full_path (N:=M) (A₀:=A₀) hd hc hn hPer hH hA
  have hF:Continuous ((criticalIter d c)^[i.val]):=
    (show Continuous (criticalIter d c) from continuous_id.pow d |>.add continuous_const).iterate _
  have hMap:MapsTo ((criticalIter d c)^[i.val]) (horizonPunctures d c M)ᶜ (finitePostcritical d c M)ᶜ:=
    fun z hz=>horizonPunctures_iff.1 hz i.val i.isLt
  have hFull:=hR.compOn hF.continuousOn hMap
  have hRefl:=Lnd.refl hFull.1 (hFull.2.1.mono_left landed_sub)
  have hEnd:(((criticalIter d c)^[i.val])∘highPhysicalArm hd c x H A₀ A) 1=
      (((criticalIter d c)^[i.val])∘g) 0:=by
    simp only[Function.comp_apply,hR.2.2.2,G.2.2.1]
  have h:=hRefl.cat (hClass i) hEnd
  simpa only[forwardAccess,i,comp_join_eq] using h

end GeneralMultibrot.ActualNormalizedFilledEnd
