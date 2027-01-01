/- Continuous selection of the actual boundary point in a moving
closed Riemann disk; compact graph uniqueness gives exact continuity,
so no global boundary derivative chart hypothesis is introduced. -/
module
public import GeneralMultibrot.UnboundedAreaPhysicalClosedFamily
public import GeneralMultibrot.UnboundedAreaActualBlaschkeBound
public import Mathlib.Topology.Maps.Proper.Basic
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CriticalValueBlaschkeMotion GeneralMultibrot.MultiplierDiskBasinFamily
open GeneralMultibrot.ActualMotionQuasisymmetry GeneralMultibrot.UnboundedAreaPhysicalClosedFamily
open GeneralMultibrot.UnboundedAreaActualBlaschkeBound GeneralMultibrot.ActualBasinBlaschke
open GeneralMultibrot.Slod GeneralMultibrot.FatouComponentCover GeneralMultibrot.CenterBasinChart
open GeneralMultibrot.ActualLogRayDepth GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
namespace GeneralMultibrot.UnboundedAreaBoundarySelection
set_option maxHeartbeats 1800000

theorem compact_unique_selection_continuous {α K V:Type*} [TopologicalSpace α]
    [TopologicalSpace K] [CompactSpace K] [TopologicalSpace V] [T2Space V]
    {F:α × K→V}{W:α→V}{g:α→K}(hF:Continuous F)(hW:Continuous W)
    (hEq:∀s k,F (s,k)=W s↔k=g s):Continuous g:=by
  apply continuous_iff_isClosed.2
  intro C hC
  have hGraph:IsClosed {p:α × K|F p=W p.1}:=isClosed_eq hF (hW.comp continuous_fst)
  have hS:IsClosed ({p:α × K|F p=W p.1}∩(univ×ˢC)):=hGraph.inter (isClosed_univ.prod hC)
  have hI:Prod.fst '' ({p:α × K|F p=W p.1}∩(univ×ˢC))=g⁻¹' C:=by
    ext s;constructor
    · rintro ⟨⟨a,k⟩,⟨he,hk⟩,rfl⟩
      have hh: k=g a:=(hEq a k).1 he
      exact hh ▸ hk.2
    · intro hs
      exact ⟨(s,g s),⟨(hEq s (g s)).2 rfl,mem_univ _,hs⟩,rfl⟩
  rw [←hI]
  exact isClosedMap_fst_of_compactSpace _ hS

/-- Literal angular inverse of the selected repelling physical mark. -/
theorem actual_moving_boundary_selection {d n:ℕ}{c:ℂ}
    (A:HyperbolicMultiplierChart d n c)
    (F:CriticalValueBlaschkeMotion.Family d n (H d c))
    (B:∀s:D,ClosedBasinDisc (fatouComponent d (parameter A s) (parameter A s)) (F.a (parameter A s)))
    (hB:∀s,(B s).toBasinDisc=F.G (parameter A s))
    (hJ:Continuous (fun p:D × closedBall (0:ℂ) 1=>(B p.1).Ψ p.2))
    {W:D→ℂ}(hW:Continuous W)
    (hFront:∀s,W s∈frontier (fatouComponent d (parameter A s) (parameter A s))):
    ∃ ω:D→ℂ,Continuous ω∧∀s,‖ω s‖=1∧(B s).Ψ (ω s)=W s:=by
  have hEx(s:D):∃u:closedBall (0:ℂ) 1,(B s).Ψ u=W s:=by
    obtain ⟨u,hu,he⟩:=(B s).bij.surjOn (frontier_subset_closure (hFront s))
    exact ⟨⟨u,hu⟩,he⟩
  choose ω hω using hEx
  let K:=closedBall (0:ℂ) 1
  haveI:CompactSpace K:=(isCompact_iff_compactSpace.1 (isCompact_closedBall _ _))
  have hC:Continuous ω:=compact_unique_selection_continuous hJ hW (fun s k=>⟨
    fun h=>Subtype.ext ((B s).bij.injOn k.2 (ω s).2 (h.trans (hω s).symm)),fun h=>h ▸ hω s⟩)
  refine ⟨(fun s=>(ω s:ℂ)),continuous_subtype_val.comp hC,?_⟩
  intro s
  have hNorm:=mem_closedBall_zero_iff.1 (ω s).2
  refine ⟨le_antisymm hNorm ?_,hω s⟩
  by_contra! hn
  have hωB:((ω s):ℂ)∈ball (0:ℂ) 1:=mem_ball_zero_iff.2 hn
  have hwU:W s∈fatouComponent d (parameter A s) (parameter A s):=by
    rw [←hω s,(B s).eqOpen hωB]
    exact (B s).ψbij.mapsTo hωB
  have hF:=hFront s
  rw [(fatouComponent_isOpen _ _ _).frontier_eq] at hF
  exact hF.2 hwU

/-- Physical ray motion and the center contact imply that the same
canonical mark remains a boundary point of the actual critical-value
basin. -/
theorem actual_ray_motion_boundary {d n:ℕ}(hd:2≤d){c:ℂ}
    (A:HyperbolicMultiplierChart d n c)(M:Motion)
    (hRay:∀s:D,∀ζ,0<ζ.re→M.H s (logRay d hd A.center ζ)=logRay d hd (parameter A s) ζ)
    (hDom:∀s:D,M.H s '' fatouComponent d A.center A.center=fatouComponent d (parameter A s) (parameter A s))
    {z:ℂ}(hz:z∈frontier (fatouComponent d A.center A.center)) {u:ℂ}(hu:‖u‖=1)
    (hL:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) A.center u) (𝓝[>] (0:ℝ)) (𝓝 z))
    {W:D→ℂ}(hW:∀s,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) (parameter A s) u) (𝓝[>] (0:ℝ)) (𝓝 (W s))):
    ∀s,W s∈frontier (fatouComponent d (parameter A s) (parameter A s)):=by
  intro s
  have huExp:exp ((arg u:ℂ)*I)=u:=by
    have h:=norm_mul_exp_arg_mul_I u
    rwa [hu,ofReal_one,one_mul] at h
  have hLog(a:ℂ)(t:ℝ):logRay d hd a ((t:ℂ)+(arg u:ℂ)*I)=
      rayPt (fun p=>globalChi d hd p.1 p.2) a u t:=by
    unfold logRay rayPt
    rw [Complex.exp_add,←Complex.ofReal_exp,huExp]
  have e:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) (parameter A s) u) (𝓝[>] (0:ℝ)) (𝓝 (M.H s z)):=by
    apply ((M.H s).continuous.continuousAt.tendsto.comp hL).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have h:=hRay s ((t:ℂ)+(arg u:ℂ)*I) (by simpa [mul_re,add_re] using ht)
    simpa only [hLog,Function.comp_def] using h
  have he:W s=M.H s z:=tendsto_nhds_unique (hW s) e
  rw [he,←hDom s,←(M.H s).image_frontier]
  exact mem_image_of_mem _ hz

end GeneralMultibrot.UnboundedAreaBoundarySelection
