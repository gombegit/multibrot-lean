/-
Private general-degree Multibrot. Full genuine open ordinary intervals
on the ideal circle of one actual spliced star disk. Analytic reflection
and open mapping force no collapsed or overlapping marked sides.
-/
module
public import GeneralMultibrot.ActualStarDiskIdealLimits
public import GeneralMultibrot.AnalyticStripReflection

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualStarDiskIdealLimits
open GeneralMultibrot.BoundedCoverWidth GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.AnnularTurnLift GeneralMultibrot.AnalyticStripReflection
noncomputable section
namespace GeneralMultibrot.ActualStarDiskIdealArcs
set_option maxHeartbeats 2100000

/-- Local reflected map at one actual boundary side point. The
interior positive side remains precisely in the original sector. -/
structure SideGerm (g:ℂ→ℂ) (h a b s:ℝ) where
  U:Set ℂ
  openU:IsOpen U
  atSide:((s:ℂ)*I)∈U
  F:ℂ→ℂ
  holo:DifferentiableOn ℂ F U
  same:EqOn F g (U∩cutSector h a b)
  inner:∀z∈U,0<z.re→‖F z‖<1
  outer:∀z∈U,z.re<0→1<‖F z‖
  circle:∀z∈U,z.re=0→‖F z‖=1
  positive:∀z∈U,0<z.re→z∈cutSector h a b
  ordinate:∀z∈U,z.im∈Ioo a b
  limit:Tendsto g (𝓝[cutSector h a b] ((s:ℂ)*I)) (𝓝 (F ((s:ℂ)*I)))

/-- Shrinking the actual local chart to the genuine open ordinate
interval supplies the full side germ used in the topological order. -/
theorem actual_sector_side_germ {D Ω K:Set ℂ} {R ψ:ℂ→ℂ} {h a b:ℝ}
    (hD:IsOpen D) {x:ℂ} (hψ:TauCeti.IsNormalizedRiemannMapOn ψ D x)
    (A:AnnularStripCover h (Ω\K) R) (hab:a<b)
    (hK:IsCompact K) (hKD:Disjoint K D)
    (hLow:∀O∈𝓝ˢ K,∃ε>0,∀z∈verticalStrip h,z.re<ε→R z∈O)
    (hS:R '' cutSector h a b⊆D) (hxNot:x∉R '' cutSector h a b)
    {s:ℝ} (hs:s∈Ioo a b) :
    Nonempty (SideGerm (ψ∘R) h a b s) := by
  obtain ⟨U,hU,hsU,F,hFd,hEq,_,_,hOut,hCirc,hPos,hLim⟩:=
    actual_sector_local_ideal_reflection hD hψ A hab hK hKD hLow hS hxNot hs
  let W:=U∩{z:ℂ|z.im∈Ioo a b}
  have hW:IsOpen W:=hU.inter (isOpen_Ioo.preimage continuous_im)
  have hsW:((s:ℂ)*I)∈W:=⟨hsU,by simpa using hs⟩
  refine ⟨{
    U := W
    openU := hW
    atSide := hsW
    F := F
    holo := hFd.mono inter_subset_left
    same := by intro z hz;exact hEq ⟨hz.1.1,hz.2⟩
    inner := ?_
    outer := fun z hz=>hOut z hz.1
    circle := fun z hz=>hCirc z hz.1
    positive := fun z hz=>hPos z hz.1
    ordinate := fun _ hz=>hz.2
    limit := hLim }⟩
  intro z hz hpos
  have hzS:=hPos z hz.1 hpos
  rw [hEq ⟨hz.1,hzS⟩]
  exact mem_ball_zero_iff.1 (hψ.mapsTo (hS ⟨z,hzS,rfl⟩))

/-- A reflected side point is an actual open-image point. Such
neighborhoods contain true disk interior images from the right side,
never from the reflected or axis side. -/
theorem SideGerm.image_nhds {g:ℂ→ℂ} {h a b s:ℝ} (G:SideGerm g h a b s)
    {W:Set ℂ} (hW:IsOpen W) (hsW:((s:ℂ)*I)∈W) (hWU:W⊆G.U) :
    G.F '' W∈𝓝 (G.F ((s:ℂ)*I)) := by
  let z:=((s:ℂ)*I)
  have hzr:z.re=0:=by simp [z]
  have hn:𝓝 (G.F z)≤map G.F (𝓝 z):=by
    apply ((G.holo.analyticAt (G.openU.mem_nhds G.atSide)).eventually_constant_or_nhds_le_map_nhds).resolve_left
    intro hConst
    have hfre:∃ᶠ w in 𝓝 z,w∈verticalStrip 1:=mem_closure_iff_frequently.1 (axis_mem_closure_strip one_pos hzr)
    have hUE:∀ᶠ w in 𝓝 z,w∈G.U:=G.openU.mem_nhds G.atSide
    obtain ⟨w,hw,hwU,he⟩:=(hfre.and_eventually (hUE.and hConst)).exists
    have h:=G.inner w hwU hw.1
    rw [he,G.circle z G.atSide hzr] at h
    exact (lt_irrefl _ h)
  exact hn (image_mem_map (hW.mem_nhds hsW))

/-- Coincident ideal values force two actual interior preimages in
any chosen local reflected neighborhoods. This handles different
true sectors and distinct boundary coordinates of the same sector. -/
theorem reflected_side_overlap {g g':ℂ→ℂ} {h a b s h' a' b' s':ℝ}
    (G:SideGerm g h a b s) (G':SideGerm g' h' a' b' s')
    {W W':Set ℂ} (hW:IsOpen W) (hW':IsOpen W') (hsW:((s:ℂ)*I)∈W)
    (hsW':((s':ℂ)*I)∈W') (hWU:W⊆G.U) (hWU':W'⊆G'.U)
    (hEq:G.F ((s:ℂ)*I)=G'.F ((s':ℂ)*I)) :
    ∃z∈W,∃w∈W',z∈cutSector h a b∧w∈cutSector h' a' b'∧g z=g' w := by
  let q:=G.F ((s:ℂ)*I)
  have hq:‖q‖=1:=G.circle _ G.atSide (by simp)
  have hN:G.F '' W∩G'.F '' W'∈𝓝 q:=inter_mem (G.image_nhds hW hsW hWU)
    (by dsimp [q];rw [hEq];exact G'.image_nhds hW' hsW' hWU')
  have hcl:q∈closure (ball (0:ℂ) 1):=by rw [closure_ball _ (by norm_num)];exact mem_closedBall_zero_iff.2 hq.le
  obtain ⟨v,⟨hv1,hv2⟩,hvB⟩:=mem_closure_iff_nhds.1 hcl _ hN
  obtain ⟨z,hz,he⟩:=hv1
  obtain ⟨w,hw,hwe⟩:=hv2
  have hV:‖v‖<1:=mem_ball_zero_iff.1 hvB
  have hzpos:0<z.re:=by
    by_contra! hn
    rcases hn.eq_or_lt with hn|hn
    · exact (not_le_of_gt hV) (he ▸ (G.circle z (hWU hz) hn).ge)
    · exact (not_le_of_gt hV) (he ▸ (G.outer z (hWU hz) hn).le)
  have hwpos:0<w.re:=by
    by_contra! hn
    rcases hn.eq_or_lt with hn|hn
    · exact (not_le_of_gt hV) (hwe ▸ (G'.circle w (hWU' hw) hn).ge)
    · exact (not_le_of_gt hV) (hwe ▸ (G'.outer w (hWU' hw) hn).le)
  have hzS:=G.positive z (hWU hz) hzpos
  have hwS:=G'.positive w (hWU' hw) hwpos
  exact ⟨z,hz,w,hw,hzS,hwS,(G.same ⟨hWU hz,hzS⟩).symm.trans (he.trans (hwe.symm.trans (G'.same ⟨hWU' hw,hwS⟩)))⟩

/-- The left-edge approach filter is nontrivial at all interior
ordinates of the genuine physical sector coordinate. -/
theorem sector_side_mem_closure {h a b s:ℝ} (hh:0<h) (hs:s∈Ioo a b) :
    ((s:ℂ)*I)∈closure (cutSector h a b) := by
  have hCl:(0:ℝ)∈closure (Ioo 0 h):=by rw [closure_Ioo hh.ne];exact ⟨le_rfl,hh.le⟩
  let P:=fun t:ℝ=>(t:ℂ)+(s:ℂ)*I
  have hp:=mem_closure_image (show Continuous P by dsimp [P];fun_prop).continuousAt hCl
  have hSub:P '' Ioo 0 h⊆cutSector h a b:=by
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨by simpa [P,verticalStrip] using ht,by simpa [P] using hs⟩
  simpa [P] using closure_mono hSub hp

/-- The full genuine ordinary side is a continuous injective open
arc of the ideal unit circle, with full within-sector boundary limits
for every real phase in the actual open side interval. -/
theorem actual_ideal_side_arc {g:ℂ→ℂ} {h a b:ℝ} (hh:0<h)
    (hInj:InjOn g (cutSector h a b))
    (hG:∀s∈Ioo a b,Nonempty (SideGerm g h a b s)) :
    ∃ J:ℝ→ℂ,ContinuousOn J (Ioo a b)∧InjOn J (Ioo a b)∧
      (∀s∈Ioo a b,‖J s‖=1∧Tendsto g (𝓝[cutSector h a b] ((s:ℂ)*I)) (𝓝 (J s)))∧
      ∀s∈Ioo a b,∃W:Set ℂ,IsOpen W∧J s∈W∧
        W∩{z:ℂ|‖z‖=1}⊆J '' Ioo a b := by
  classical
  let G:=fun s hs=>(hG s hs).some
  let J:=fun s:ℝ=>if hs:s∈Ioo a b then (G s hs).F ((s:ℂ)*I) else 0
  have hJ(s:ℝ)(hs:s∈Ioo a b):J s=(G s hs).F ((s:ℂ)*I):=dif_pos hs
  have hLim(s:ℝ)(hs:s∈Ioo a b):‖J s‖=1∧Tendsto g (𝓝[cutSector h a b] ((s:ℂ)*I)) (𝓝 (J s)):=by
    rw [hJ s hs]
    exact ⟨(G s hs).circle _ (G s hs).atSide (by simp),(G s hs).limit⟩
  have hAgree(s:ℝ)(hs:s∈Ioo a b)(t:ℝ)(ht:t∈Ioo a b)(htU:((t:ℂ)*I)∈(G s hs).U):
      J t=(G s hs).F ((t:ℂ)*I):=by
    haveI : NeBot (𝓝[cutSector h a b] ((t:ℂ)*I)):=mem_closure_iff_nhdsWithin_neBot.1 (sector_side_mem_closure hh ht)
    apply tendsto_nhds_unique (hLim t ht).2
    have hT:Tendsto (G s hs).F (𝓝[cutSector h a b] ((t:ℂ)*I)) (𝓝 ((G s hs).F ((t:ℂ)*I))):=
      ((G s hs).holo.differentiableAt ((G s hs).openU.mem_nhds htU)).continuousAt.continuousWithinAt
    exact hT.congr' (by
      filter_upwards [nhdsWithin_le_nhds ((G s hs).openU.mem_nhds htU),self_mem_nhdsWithin] with z hz hzS
      exact (G s hs).same ⟨hz,hzS⟩)
  refine ⟨J,?_,?_,hLim,?_⟩
  · intro s hs
    let P:=fun t:ℝ=>(t:ℂ)*I
    have hP:Continuous P:=by dsimp [P];fun_prop
    have hGcont:ContinuousAt ((G s hs).F) (P s):=((G s hs).holo.differentiableAt ((G s hs).openU.mem_nhds (G s hs).atSide)).continuousAt
    have he:Tendsto ((G s hs).F∘P) (𝓝[Ioo a b] s) (𝓝 (J s)):=by
      rw [hJ s hs]
      exact (hGcont.comp hP.continuousAt).continuousWithinAt
    exact he.congr' (by
      have hPU:∀ᶠ t in 𝓝 s,P t∈(G s hs).U:=hP.continuousAt.tendsto.eventually ((G s hs).openU.mem_nhds (G s hs).atSide)
      filter_upwards [hPU.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t htU ht
      exact (hAgree s hs t ht htU).symm)
  · intro s hs t ht he
    by_contra hne
    have haxis:((s:ℂ)*I)≠((t:ℂ)*I):=fun h=>hne (by simpa using congrArg Complex.im h)
    obtain ⟨U,V,hU,hV,hsU,htV,hDis⟩:=t2_separation haxis
    have heq:(G s hs).F ((s:ℂ)*I)=(G t ht).F ((t:ℂ)*I):=(hJ s hs).symm.trans (he.trans (hJ t ht))
    obtain ⟨z,hz,w,hw,hzS,hwS,he'⟩:=reflected_side_overlap (G s hs) (G t ht)
      (hU.inter (G s hs).openU) (hV.inter (G t ht).openU) ⟨hsU,(G s hs).atSide⟩ ⟨htV,(G t ht).atSide⟩
      inter_subset_right inter_subset_right heq
    exact disjoint_left.1 hDis hz.1 ((hInj hzS hwS he').symm ▸ hw.1)
  · intro s hs
    have hN:(G s hs).F '' (G s hs).U∈𝓝 (J s):=by rw [hJ s hs];exact (G s hs).image_nhds (G s hs).openU (G s hs).atSide Subset.rfl
    obtain ⟨W,hWU,hWo,hsW⟩:=_root_.mem_nhds_iff.1 hN
    refine ⟨W,hWo,hsW,?_⟩
    rintro z ⟨hz,hNorm⟩
    obtain ⟨w,hw,he⟩:=hWU hz
    have hzr:w.re=0:=by
      rcases lt_trichotomy w.re 0 with hn|hn|hp
      · exact ((not_lt_of_ge (show ‖z‖≤1 from hNorm.le)) (he ▸ (G s hs).outer w hw hn)).elim
      · exact hn
      · exact ((not_lt_of_ge (show 1≤‖z‖ from hNorm.ge)) (he ▸ (G s hs).inner w hw hp)).elim
    have hAxis:w=(w.im:ℂ)*I:=by apply Complex.ext <;> simp [hzr]
    have hT:w.im∈Ioo a b:=(G s hs).ordinate w hw
    exact ⟨w.im,hT,(hAgree s hs w.im hT (hAxis ▸ hw)).trans (by rw [←hAxis];exact he)⟩

/-- Distinct physically disjoint sectors have disjoint ideal arc
coordinates in the same true normalized star disk. -/
theorem actual_disjoint_sector_ideal_limits {D V W:Set ℂ} {ψ R R':ℂ→ℂ}
    {h a b s h' a' b' s':ℝ}
    (G:SideGerm (ψ∘R) h a b s) (G':SideGerm (ψ∘R') h' a' b' s')
    (hS:R '' cutSector h a b⊆V) (hS':R' '' cutSector h' a' b'⊆W)
    (hVD:V⊆D) (hWD:W⊆D) (hDis:Disjoint V W) (hψ:InjOn ψ D) :
    G.F ((s:ℂ)*I)≠G'.F ((s':ℂ)*I) := by
  intro he
  obtain ⟨z,_,w,_,hz,hw,he'⟩:=reflected_side_overlap G G' G.openU G'.openU G.atSide G'.atSide Subset.rfl Subset.rfl he
  have hzV:R z∈V:=hS ⟨z,hz,rfl⟩
  have hwW:R' w∈W:=hS' ⟨w,hw,rfl⟩
  have h:=hψ (hVD hzV) (hWD hwW) he'
  exact disjoint_left.1 hDis hzV (h.symm ▸ hwW)

end GeneralMultibrot.ActualStarDiskIdealArcs
