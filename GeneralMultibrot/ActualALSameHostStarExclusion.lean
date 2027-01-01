/- Genuine H1 same-host exclusion. A true completed lower-upper
proper reference cannot have both ends in one actual host flower
while its physical interior is in a single true simply connected
star. Both sufficiently low tails are lifted in the SAME unique
sector of that host. Annular integer deck shifts preserve their
low global coordinates. Pin the lift on the full star disk,
compare it on the literal path and on the whole fixed sector by
actual covering uniqueness. The terminal global strip height is
low, contradicting its prescribed high ideal limit. Source only. -/
module
public import GeneralMultibrot.ActualALLagH1ReferenceProvider
public import GeneralMultibrot.ActualPhaseACutCellLowerTail
public import GeneralMultibrot.ActualPhaseARingCutCompatibility
public import GeneralMultibrot.CanonicalActualPeripheralFiberCount
public import GeneralMultibrot.ActualReturnDiskNormalForm

@[expose] public section
open Set Filter Topology Complex Function unitInterval Metric Bornology
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseAStarDiskSetup
open GeneralMultibrot.ActualPhaseAStarPathClassification GeneralMultibrot.ActualPhaseAGlobalStarWidths
open GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualCutCellSetup
open GeneralMultibrot.ActualPhaseARingCutCompatibility GeneralMultibrot.ActualPhaseACutCellLowerTail
open GeneralMultibrot.ActualALPhysicalMarkedEndSystem GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.ActualLowEndPositiveDeck
open GeneralMultibrot.BoundedCoverWidth (verticalStrip)
open GeneralMultibrot.CanonicalStripAutomorphism (convex_S)
open GeneralMultibrot.ActualReturnDiskNormalForm GeneralMultibrot.ExteriorCovering
open GeneralMultibrot.RepellingLandingMotion
noncomputable section
open GeneralMultibrot.ActualPhaseANestedRefinement (CellSystem)
open GeneralMultibrot.ActualPhaseARelativeAttachment (ReturnGeom)
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 3600000

def horizontalCutSector {d:ℕ}{hd:2≤d}{c:ℂ}{H:ℝ}{X Ω K:Set ℂ}
    (B:CutCell hd c X Ω K H)(j:Fin B.m):Set ℂ:=
  {z|z∈S B.h∧z.re∈Ioo (-B.r (j.val+1)) (-B.r j)}

theorem actual_AL_horizontalSector_convex {d:ℕ}{hd:2≤d}{c:ℂ}{H:ℝ}{X Ω K:Set ℂ}
    (B:CutCell hd c X Ω K H)(j:Fin B.m):
    Convex ℝ (horizontalCutSector B j):=
  (convex_S B.h).inter ((convex_Ioo _ _).linear_preimage Complex.reLm)

theorem actual_AL_horizontalSector_rotate {d:ℕ}{hd:2≤d}{c:ℂ}{H:ℝ}{X Ω K:Set ℂ}
    (B:CutCell hd c X Ω K H)(j:Fin B.m){z:ℂ}(hz:z∈horizontalCutSector B j):
    -Complex.I*z∈cutSector B.h (B.r j) (B.r (j.val+1)):=by
  refine ⟨rotate_to_vertical hz.1,?_⟩
  have he:(-Complex.I*z).im= -z.re:=by simp [mul_im]
  rw [he]
  exact ⟨by linarith [hz.2.2],by linarith [hz.2.1]⟩

/-- Given a true global low lift of a point in the designated
actual physical sector, put its local annular lift into that SAME
fixed sector. The true annular integer deck shift leaves the
global low-strip height unchanged. -/
theorem actual_AL_fixed_sector_low_lift {d:ℕ}{hd:2≤d}{c:ℂ}{H:ℝ}{X Ω K:Set ℂ}
    (B:CutCell hd c X Ω K H)(j:Fin B.m)
    {P:ℂ→ℂ}{k:ℝ}(E:EndTransport (fun z=>B.R (-Complex.I*z)) P id B.h k)
    {r τ:ℝ}(hrh:r<B.h)(hBand:S τ⊆E.T '' S r)
    {w v:ℂ}(hw:w∈S τ)(hP:P w=v)(hSect:v∈B.sector j):
    ∃z∈horizontalCutSector B j,P (E.T z)=v∧(E.T z).im=w.im:=by
  obtain ⟨z,hz,hEz⟩:=hBand hw
  have hzS:z∈S B.h:=⟨hz.1,hz.2.trans hrh⟩
  obtain ⟨u,hu,huP⟩:=hSect
  have hR:B.R (-Complex.I*z)=B.R u:=by
    have h:=E.c z hzS
    rw [hEz,hP] at h
    exact h.symm.trans huP.symm
  obtain ⟨n,hn⟩:=B.fibers (-Complex.I*z) (rotate_to_vertical hzS) u hu.1 hR
  let z':ℂ:=Complex.I*u
  have hz'S:z'∈S B.h:=rotate_to_horizontal hu.1
  have hz'R:z'.re∈Ioo (-B.r (j.val+1)) (-B.r j):=by
    change (Complex.I*u).re∈_
    simp only [mul_re,I_re,I_im,zero_mul,one_mul,zero_sub]
    exact ⟨by linarith [hu.2.2],by linarith [hu.2.1]⟩
  have hEq:z'=z+(-n:ℤ):=by
    dsimp [z'];rw [hn]
    push_cast
    linear_combination (-z+(n:ℂ))*Complex.I_sq
  have hTurn:∀z∈S B.h,E.T (z+1)=E.T z+(1:ℤ):=by simpa using E.per
  have hET:E.T z'=w+(-n:ℤ):=by
    rw [hEq,actual_peripheral_lift_int_shift hTurn z hzS (-n),hEz]
    simp
  refine ⟨z',⟨hz'S,hz'R⟩,?_,by rw [hET];simp⟩
  have hRot:-Complex.I*z'=u:=by dsimp [z'];linear_combination -u*Complex.I_sq
  rw [E.c _ hz'S,hRot,huP,id_eq]

/-- Same actual sector at both ends of a physical star reference
forces lower-to-lower, not a lower-to-upper proper path in its
true global end cover. The star need only be the actual simply
connected open domain constructed in Phase A. -/
theorem actual_AL_single_sector_no_upper_proper {d:ℕ}{hd:2≤d}{c:ℂ}{H:ℝ}{X Ω K Y Δ:Set ℂ}
    (B:CutCell hd c X Ω K H)(j:Fin B.m)(hΩ:IsOpen Ω)(hKΩ:K⊆Ω)
    {P:ℂ→ℂ}{k:ℝ}(A:AF Y (𝓝ˢ K) P k)
    (E:EndTransport (fun z=>B.R (-Complex.I*z)) P id B.h k)
    {r τ:ℝ}(hrh:r<B.h)(hτ:0<τ)(hBand:S τ⊆E.T '' S r)
    (hExhaust:∀s>0,∃O:Set ℂ,IsOpen O∧K⊆O∧O∩Y⊆P '' S s)
    (hΔo:IsOpen Δ)(hΔs:IsSimplyConnected Δ)(hΔb:IsBounded Δ)(hΔY:Δ⊆Y)
    {x:ℂ}(hx:x∈Δ)(hSec:B.sector j⊆Δ)(hUnique:Δ∩Ω⊆B.sector j)
    {J:Set ℝ}(ζ:ProperIdealPath k 0 k univ J)(ξ:C(I,ℂ))
    (h0:ξ 0∈K)(h1:ξ 1∈K)(hξ:∀u∈Ioo (0:I) 1,ξ u∈Δ)
    (hTrace:∀u∈Ioo (0:I) 1,P (ζ.path u)=ξ u):False:=by
  obtain ⟨ε,hε,hInj⟩:=A.inj
  let s:=min (min τ ε) k/2
  have hs₀:0<min (min τ ε) k:=lt_min (lt_min hτ hε) A.h_pos
  have hs:0<s:=half_pos hs₀
  have hsτ:s<τ:=(half_lt_self hs₀).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hsε:s<ε:=(half_lt_self hs₀).trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hsk:s<k:=(half_lt_self hs₀).trans_le (min_le_right _ _)
  obtain ⟨O,hOo,hKO,hNear⟩:=hExhaust s hs
  let U:=O∩Ω
  have hUo:IsOpen U:=hOo.inter hΩ
  have hKU:K⊆U:=fun z hz=>⟨hKO hz,hKΩ hz⟩
  have hEndCl(e:I)(he:e=0∨e=1):e∈closure (Ioo (0:I) 1):=by
    rw [closure_Ioo (by norm_num:(0:I)≠1)]
    rcases he with rfl|rfl <;> simp
  have hStart:ξ⁻¹'U∩{u:I|(ζ.path u).im<s}∈𝓝 (0:I):=
    inter_mem (ξ.continuous.continuousAt (hUo.mem_nhds (hKU h0)))
      ((isOpen_lt (continuous_im.comp ζ.path.continuous) continuous_const).mem_nhds (by change (ζ.path 0).im<s; rw [ζ.start.2];exact hs))
  have hFinish:ξ⁻¹'U∩{u:I|s<(ζ.path u).im}∈𝓝 (1:I):=
    inter_mem (ξ.continuous.continuousAt (hUo.mem_nhds (hKU h1)))
      ((isOpen_lt continuous_const (continuous_im.comp ζ.path.continuous)).mem_nhds (by change s<(ζ.path 1).im; rw [ζ.finish.2];exact hsk))
  obtain ⟨u₀,hu₀,hu₀I⟩:=mem_closure_iff_nhds.mp (hEndCl 0 (Or.inl rfl)) _ hStart
  obtain ⟨u₁,hu₁,hu₁I⟩:=mem_closure_iff_nhds.mp (hEndCl 1 (Or.inr rfl)) _ hFinish
  have hPick(u:I)(hu:u∈Ioo (0:I) 1)(huU:ξ u∈U):
      ∃z∈horizontalCutSector B j,P (E.T z)=ξ u∧(E.T z).im<s:=by
    obtain ⟨w,hw,hwP⟩:=hNear ⟨huU.1,hΔY (hξ u hu)⟩
    have hwτ:w∈S τ:=⟨hw.1,hw.2.trans hsτ⟩
    obtain ⟨z,hz,hP,hIm⟩:=actual_AL_fixed_sector_low_lift B j E hrh hBand hwτ hwP (hUnique ⟨hξ u hu,huU.2⟩)
    exact ⟨z,hz,hP,by rw [hIm];exact hw.2⟩
  obtain ⟨z₀,hz₀,hP₀,hz₀s⟩:=hPick u₀ hu₀I hu₀.1
  obtain ⟨z₁,hz₁,hP₁,hz₁s⟩:=hPick u₁ hu₁I hu₁.1
  obtain ⟨n,hn⟩:=hInj _ (E.m hz₀.1) _ (ζ.interior u₀ hu₀I)
    (hz₀s.trans hsε) (hu₀.2.trans hsε) (hP₀.trans (hTrace u₀ hu₀I).symm)
  obtain ⟨D⟩:=actual_disk_coordinates hΔo hΔs hΔb hx
  obtain ⟨L,Ld,Lm,Lproj,Lbase⟩:=A.lift (ball (0:ℂ) 1) isOpen_ball (convex_ball _ _)
    D.φ D.φd (D.φb.mapsTo.mono_right hΔY) _ (D.ψb.mapsTo (hξ u₀ hu₀I))
    (ζ.path u₀) (ζ.interior u₀ hu₀I) (by rw [D.left _ (hξ u₀ hu₀I)];exact hTrace u₀ hu₀I)
  let F:=L∘D.ψ
  have Fd:DifferentiableOn ℂ F Δ:=Ld.comp D.ψd D.ψb.mapsTo
  have Fm:MapsTo F Δ (S k):=Lm.comp D.ψb.mapsTo
  have Fp:∀z∈Δ,P (F z)=z:=by
    intro z hz
    change P (L (D.ψ z))=z
    rw [Lproj _ (D.ψb.mapsTo hz),D.left _ hz]
  have hPξ:∀u∈Ioo (0:I) 1,F (ξ u)=ζ.path u:=A.uniq isPreconnected_Ioo
    (Fd.continuousOn.comp ξ.continuous.continuousOn hξ) ζ.path.continuous.continuousOn
    (Fm.comp hξ) (fun u hu=>(Fp _ (hξ u hu)).trans (hTrace u hu).symm) hu₀I Lbase
  let S₀:=horizontalCutSector B j
  let V:=fun z:ℂ=>B.R (-Complex.I*z)
  have hV:MapsTo V S₀ Δ:=fun z hz=>hSec (mem_image_of_mem _ (actual_AL_horizontalSector_rotate B j hz))
  have hVd:DifferentiableOn ℂ V S₀:=B.ann.holo.comp (by fun_prop) (fun z hz=>rotate_to_vertical hz.1)
  have hEq₀:F (V z₀)=E.T z₀+(n:ℂ):=by
    have he:V z₀=ξ u₀:=(E.c _ hz₀.1).symm.trans hP₀
    rw [he,hPξ _ hu₀I,hn]
  have hAll:∀z∈S₀,F (V z)=E.T z+(n:ℂ):=A.uniq (actual_AL_horizontalSector_convex B j).isPreconnected
    (Fd.continuousOn.comp hVd.continuousOn hV)
    ((E.d.mono (fun z (hz:z∈S₀)=>hz.1)).continuousOn.add continuousOn_const)
    (Fm.comp hV)
    (fun z hz=>by rw [Fp _ (hV hz),A.per (E.m hz.1) n,E.c _ hz.1] <;> rfl)
    hz₀ hEq₀
  have he₁:V z₁=ξ u₁:=(E.c _ hz₁.1).symm.trans hP₁
  have hEnd:=hAll z₁ hz₁
  rw [he₁,hPξ _ hu₁I] at hEnd
  have hIm:(ζ.path u₁).im=(E.T z₁).im:=by simpa using congrArg Complex.im hEnd
  exact not_lt_of_ge (hz₁s.le) (hIm ▸ hu₁.2)

/-- Apply the preceding exact actual sector/cover argument to the
literal H1 physical model star and the same chosen marked system.
Consequently a genuine upper-lower H1 class has DISTINCT actual
coarse endpoint flowers. -/
theorem actual_AL_H1_distinct_host_proper_ends {d p q:ℕ}(hd:2≤d)(hq:2≤q){c y:ℂ}
    (hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p){H:ℝ}(hH:0<H){X:Set ℂ}
    (Lold:LittleReturn d c p)(Lnew:LittleReturn d c (p*q))(O:ReturnGeom Lold)(G:ReturnGeom Lnew)
    (St:CellSystem hd c H Lold X)
    (N:CellSystem hd c H Lnew (X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y)))
    (hSub:littleFill Lnew⊆littleFill Lold)
    (B:∀i:Fin p,CutCell hd c X (cell d hd c X H (St.sample i)) (actualFlower Lnew i) H)
    (M:MarkedSystem {z|greenPotential d c z<H} (actualFlower Lnew))
    {i₀ i₁:Fin p}{J₀ J₁:Set ℝ}
    (ζ:ProperIdealPath (M.h (some i₀)) 0 (M.h (some i₀)) J₀ J₁)(ξ:C(I,ℂ))
    (hξ0:ξ 0∈actualFlower Lnew i₀)(hξ1:ξ 1∈actualFlower Lnew i₁)
    (hTrace:∀t∈Ioo (0:I) 1,M.P (some i₀) (ζ.path t)=ξ t)
    (x:↥X)(hStar:∀t∈Ioo (0:I) 1,ξ t∈actualStarDisk St B x)
    (hHost:∃j:Fin (B i₀).m,((B i₀).b j:ℂ)=x.1):i₀≠i₁:=by
  intro hSame
  subst i₁
  let i:=i₀
  let K:=actualFlower Lnew i
  let Ω:=cell d hd c X H (St.sample i)
  let Δ:=actualStarDisk St B x
  let Y:=physicalDomain {z|greenPotential d c z<H} (actualFlower Lnew)
  have hYEq:Y=flowerComplement Lnew H:=by
    ext z
    simp [Y,physicalDomain,flowerComplement,outer]
  have hGeo:=actual_state_next_flowers hd hq hc hy hH Lold Lnew O G St N hSub
  have hKΩ:K⊆Ω:=(hGeo i).2.2.2.2.2.2
  have hKc:IsClosed K:=(hGeo i).1.isClosed
  have hΩo:IsOpen Ω:=(St.jordan i).isOpen
  obtain ⟨hE,_,hD,_,_⟩:=actual_state_star_disks hd hq hc hy hH Lold Lnew O G St N hSub B
  have hΔEq:Δ=connectedComponentIn (obstacle (Lnew:=Lnew) St B)ᶜ x.1:=(hD x).1
  have hΔo:IsOpen Δ:=hΔEq.symm ▸ hE.isOpen_compl.connectedComponentIn
  have hΔs:IsSimplyConnected Δ:=(hD x).2
  have hx:x.1∈Δ:=by
    rw [hΔEq]
    exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp (hΔEq ▸ hΔs.isPathConnected.nonempty))
  have hΔY:Δ⊆Y:=by
    rw [hΔEq,hYEq]
    exact star_disk_in_flowerComplement St B x
  have hΔb:IsBounded Δ:=(isCompact_greenSet hd c (show IsCompact (Icc 0 H) from isCompact_Icc)).isBounded.subset
    (fun z hz=>⟨greenPotential_nonneg d hd c z,(hΔY hz).1.le⟩)
  let A:UniversalEnd Y (𝓝ˢ K) (M.θ i) (M.P (some i)) (M.h (some i)):=M.Uend i
  have hInc:Ω\K⊆Y:=hYEq.symm ▸ (actual_state_ring_cut_compatibility hd hq hc hy hH Lold Lnew O G St N hSub B i).1
  obtain ⟨E,r,τ,hr,hrh,hτ,hτh,_,hBand⟩:=actual_cutcell_global_lower_band (B i) hΩo hKc A hInc
  obtain ⟨j,hj⟩:=hHost
  have hSec:(B i).sector j⊆Δ:=fun z hz=>Or.inr (mem_iUnion.2 ⟨i,mem_iUnion.2 ⟨j,mem_iUnion.2 ⟨hj,hz⟩⟩⟩)
  have hUnique:Δ∩Ω⊆(B i).sector j:=by
    intro z hz
    obtain ⟨k,hk,hkz⟩:=actual_star_point_host_sector St B hz.1 hz.2
    have he:k=j:=(B i).b.injective (Subtype.ext (hk.trans hj.symm))
    exact he ▸ hkz
  have hExhaust:∀s>0,∃O:Set ℂ,IsOpen O∧K⊆O∧O∩Y⊆M.P (some i) '' S s:=by
    intro s hs
    exact M.exhaust.inner i s hs
  have AF₀:AF Y (𝓝ˢ K) (M.P (some i)) (M.h (some i)):=M.S.af (some i)
  let ζ' : ProperIdealPath (M.h (some i)) 0 (M.h (some i)) univ J₁ :=
    ⟨ζ.path,ζ.interior,⟨mem_univ _,ζ.start.2⟩,ζ.finish⟩
  exact actual_AL_single_sector_no_upper_proper (B i) j hΩo hKΩ AF₀ E hrh hτ hBand hExhaust
    hΔo hΔs hΔb hΔY hx hSec hUnique ζ' ξ hξ0 hξ1 hStar hTrace


section Relative

open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRBoundedTowerShift GeneralMultibrot.ActualFilledEndData

variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
    {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N i:ℕ}(A:PhysicalLagContext G V A₀ N)
    {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A i T')
    (R:RelativePhysicalMarkGeometry A M)(U:RelativeFineTimeData A M 1)
    (C₀:CoarseMarkAtlas A M R)(C₁:ArbitraryTimeFineMarkAtlas A M R 1 U)
    (L₀:LagEmbeddedDisk A 0)(L₁:LagEmbeddedDisk A 1)
    (Z:LagH1EndAtlas A M R U C₀ C₁ L₀ L₁)
    (W:LagH1ModelRegistry A M R U C₀ C₁ L₀ L₁ Z)
    (C:LagChosenModelCutCells A M)

include W in
theorem actual_AL_H1_source_reference_distinct_coarse_ends
    {Dsrc:SideDatum M.marked.B.S.P M.marked.B.S.h b}
    (Ref:LagH1SourceReference A M R U C₀ C₁ L₀ L₁ Z C Dsrc):
    Ref.D.arc.e≠Ref.D.arc.f:=by
  let u:=Ref.Dmod.arc.e
  let v:=Ref.Dmod.arc.f
  have hh:W.B.h (some u)=Z.D₀.model.h (some u):=congrFun W.Bh _
  let ζ:=castProperHeight hh Ref.ζm
  have hTrace:∀r∈Ioo (0:I) 1,W.B.P (some u) (ζ.path r)=Ref.ξm r:=by
    intro r hr
    rw [W.BP]
    exact Ref.modelTrace r hr
  have h0:Ref.ξm 0∈actualFlower (M.S (i+1)).P.L u:=by rw [show u = Ref.D.arc.e from Ref.modE]; exact Ref.model0
  have h1:Ref.ξm 1∈actualFlower (M.S (i+1)).P.L v:=by rw [show v = Ref.D.arc.f from Ref.modF]; exact Ref.model1
  have hHost:∃k:Fin (C u).m,((C u).b k:ℂ)=Ref.x.1:=by
    change ∃k:Fin (C Ref.Dmod.arc.e).m,((C Ref.Dmod.arc.e).b k:ℂ)=Ref.x.1
    rw [Ref.modE]
    exact Ref.host0
  have hNe:=actual_AL_H1_distinct_host_proper_ends hd (T'.bound (i+1)).1 A.support.ha
    (M.Z (i+1)).per (lagModelHeight_pos A) (M.S i).P.L (M.S (i+1)).P.L
    (M.S i).geom (M.S (i+1)).geom (M.Z i).cell M.New M.sub C W.B
    ζ Ref.ξm h0 h1 hTrace Ref.x Ref.star hHost
  change Ref.Dmod.arc.e≠Ref.Dmod.arc.f at hNe
  rw [Ref.modE,Ref.modF] at hNe
  exact hNe

include W in
theorem actual_AL_H1_source_reference_distinct_physical_ends
    {Dsrc:SideDatum M.marked.B.S.P M.marked.B.S.h b}
    (Ref:LagH1SourceReference A M R U C₀ C₁ L₀ L₁ Z C Dsrc):Dsrc.arc.e≠Dsrc.arc.f:=by
  have hNe:=actual_AL_H1_source_reference_distinct_coarse_ends A M R U C₀ C₁ L₀ L₁ Z W C Ref
  rw [←Ref.src]
  exact fun he=>hNe (Option.some.inj he)

end Relative

end GeneralMultibrot.ActualALMeasuredSelection
