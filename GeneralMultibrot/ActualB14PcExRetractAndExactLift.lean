/-  From the actual punctured-plane PcEx class to the true piece
class by the radial deformation, and then to equality of actual
normalized cover endpoints by lifting the whole fixed-end square. -/
module
public import GeneralMultibrot.ActualB14PcExPuncturedPieceRetraction
public import GeneralMultibrot.UnboundedMotionLiftCompare
@[expose] public section
noncomputable section
open Set Function Topology Metric Complex
open GeneralMultibrot.ActualNormalizedFilledEnd GeneralMultibrot.ActualB13LandedPathClass
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedMotionLiftCompare
open GeneralMultibrot.UnboundedPunctureCharts GeneralMultibrot.UnboundedDiskMetric
namespace GeneralMultibrot.ActualB14PieceQc
set_option maxHeartbeats 4100000
local notation "I₁"=>Icc (0:ℝ) 1
local notation "I₀"=>Ico (0:ℝ) 1
local notation "𝔻"=>ball (0:ℂ) 1

theorem actual_pcEx_retract_piece_class {ι:Type*}[Fintype ι]{r:ℝ}(P:RoundAtlas ι r)(hr:1<r)
    {g h:ℝ→ℂ}{x y:ℂ}(G:FullPath (pieDomain P.A P.B r) x y g)(H:FullPath (pieDomain P.A P.B r) x y h)
    (hx:x∈pcExCore P)(hy:y∈pcExCore P)(hClass:Lnd (pcExPunctured P) g h):Lnd (pieDomain P.A P.B r) g h:=by
  obtain ⟨D,hD,hDP,hDO,hD0,hFix,hD1⟩:=actual_pcEx_piece_retraction P hr
  let ρ:ℂ→ℂ:=fun z=>D (1,z)
  have hρ:ContinuousOn ρ (pcExPunctured P):=hD.comp (continuous_const.prodMk continuous_id).continuousOn (fun z hz=>⟨oI,hz⟩)
  have hρm:MapsTo ρ (pcExPunctured P) (pieDomain P.A P.B r):=fun z hz=>actual_pcEx_core_subset_piece P hr (hD1 hz)
  have hSub:=actual_pcEx_piece_subset_punctured P hr
  have hEnd:y∈pcExPunctured P:=hSub (G.2.2.2 ▸ G.2.1 oI)
  obtain ⟨K,hK,hKm,hKe,hKf⟩:=hClass.full_square (G.2.2.2.symm ▸ hEnd)
  have hProj:Lnd (pieDomain P.A P.B r) (ρ∘g) (ρ∘h):=
    ⟨ρ∘K,hρ.comp hK hKm,(hρm.comp hKm).mono_left (prod_mono_right landed_sub),
      fun t ht=>⟨congrArg ρ (hKe t ht).1,congrArg ρ (hKe t ht).2⟩,
      fun t ht=>⟨congrArg ρ (hKf t ht).1,congrArg ρ (hKf t ht).2⟩⟩
  have hDef {f:ℝ→ℂ}(F:FullPath (pieDomain P.A P.B r) x y f):Lnd (pieDomain P.A P.B r) f (ρ∘f):=by
    let K:=fun st:ℝ×ℝ=>D (st.1,f st.2)
    refine ⟨K,hD.comp (continuousOn_fst.prodMk (F.1.comp continuous_snd.continuousOn (fun st hst=>hst.2)))
      (fun st hst=>⟨hst.1,hSub (F.2.1 hst.2)⟩),fun st hst=>hDO _ hst.1 (F.2.1 (landed_sub hst.2)),
      fun t ht=>⟨hD0 _ (hSub (F.2.1 ht)),rfl⟩,?_⟩
    intro s hs
    change D (s,f 0)=f 0∧D (s,f 1)=f 1
    rw[F.2.2.1,F.2.2.2]
    exact ⟨hFix s hs x hx,hFix s hs y hy⟩
  exact (hDef G).trans (hProj.trans (hDef H).symm)

/-- Rim points belong to the actual central core, including the
outer inverted rim and each marked inner rim. -/
theorem actual_pcEx_marked_rim_core {ι:Type*}[Fintype ι]{r:ℝ}(P:RoundAtlas ι r)(hr:1<r):
    ∀i:Option ι,pieCollar P.A P.B i 1∈pcExCore P:=by
  have hr':1/r<1:=by rw[div_lt_iff₀ (zero_lt_one.trans hr)];simpa
  rintro (_|i)
  · change P.A.symm (1:ℂ)⁻¹∈pcExCore P
    rw[inv_one]
    refine ⟨by simp,?_⟩
    intro j;by_contra! h
    have he:=P.nest j (P.A.symm 1) (h.trans hr)
    rw[P.A.apply_symm_apply,norm_one] at he
    linarith
  · change (P.B i).symm 1∈pcExCore P
    have hi:‖P.B i ((P.B i).symm 1)‖=1:=by simp
    refine ⟨(P.nest i _ (hi.symm ▸ hr)).trans hr'.le,?_⟩
    intro j
    by_cases he:j=i
    · subst j;rw[hi]
    · exact hr.le.trans (P.sib i j (Ne.symm he) _ (hi.symm ▸ hr))

/-- A genuine fixed-end square of projected paths implies equality
of their actual normalized cover endpoint lifts. -/
theorem actual_piece_homotopy_lift_same_endpoint {O:Set ℂ}(hO:IsOpen O){p:ℂ→ℂ}(hp:Univ O p)
    {g h u v:ℝ→ℂ}{x y:ℂ}
    (U:FullPath 𝔻 0 x u)(V:FullPath 𝔻 0 y v)
    (hU:EqOn (p∘u) g I₁)(hV:EqOn (p∘v) h I₁)
    (hC:Lnd O g h):x=y:=by
  have hEnd:g 1∈O:=hU oI ▸ hp.maps (U.2.1 oI)
  obtain ⟨K,hK,hKm,hKe,hKf⟩:=hC.full_square hEnd
  have hK0:p 0=K (0,0):=by rw[(hKe 0 zI).1,←hU zI,Function.comp_apply,U.2.2.1]
  have h00:((0:ℝ),(0:ℝ))∈I₁×ˢI₁:=⟨zI,zI⟩
  obtain ⟨L,hL,hLm,hLe,hL0⟩:=actual_lift_convex hp hO ((convex_Icc (0:ℝ) 1).prod (convex_Icc (0:ℝ) 1))
    hK hKm h00 (mem_ball_self one_pos) hK0
  have hLeft:∀t∈I₁,L (0,t)=u t:=lift_eq (q:=p) (convex_Icc (0:ℝ) 1).isPreconnected
    (hL.comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht=>⟨zI,ht⟩)) U.1
    (fun t ht=>hp.inj_near (mem_ball1.1 (hLm ⟨zI,ht⟩)))
    (fun t ht=>by rw[hLe (0,t) ⟨zI,ht⟩,(hKe t ht).1,←hU ht];rfl) zI (hL0.trans U.2.2.1.symm)
  have hStart:∀s∈I₁,L (s,0)=0:=lift_eq (q:=p) (convex_Icc (0:ℝ) 1).isPreconnected
    (hL.comp (continuous_id.prodMk continuous_const).continuousOn (fun t ht=>⟨ht,zI⟩)) continuousOn_const
    (fun t ht=>hp.inj_near (mem_ball1.1 (hLm ⟨ht,zI⟩)))
    (fun t ht=>by rw[hLe (t,0) ⟨ht,zI⟩,(hKf t ht).1,←hU zI,Function.comp_apply,U.2.2.1]) zI hL0
  have hRight:∀t∈I₁,L (1,t)=v t:=lift_eq (q:=p) (convex_Icc (0:ℝ) 1).isPreconnected
    (hL.comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht=>⟨oI,ht⟩)) V.1
    (fun t ht=>hp.inj_near (mem_ball1.1 (hLm ⟨oI,ht⟩)))
    (fun t ht=>by rw[hLe (1,t) ⟨oI,ht⟩,(hKe t ht).2,←hV ht];rfl) zI ((hStart 1 oI).trans V.2.2.1.symm)
  have hEnd':∀s∈I₁,L (s,1)=x:=lift_eq (q:=p) (convex_Icc (0:ℝ) 1).isPreconnected
    (hL.comp (continuous_id.prodMk continuous_const).continuousOn (fun t ht=>⟨ht,oI⟩)) continuousOn_const
    (fun t ht=>hp.inj_near (mem_ball1.1 (hLm ⟨ht,oI⟩)))
    (fun t ht=>by rw[hLe (t,1) ⟨ht,oI⟩,(hKf t ht).2,←hU oI,Function.comp_apply,U.2.2.2]) zI
    ((hLeft 1 oI).trans U.2.2.2)
  exact (hEnd' 1 oI).symm.trans ((hRight 1 oI).trans V.2.2.2)

end GeneralMultibrot.ActualB14PieceQc
