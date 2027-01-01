/- Local compact-hole collapse in an actual Jordan disk, with a chosen
interior mark. The semiclosed collar controls approach to the entire
continuum; no assertion of a continuous inner boundary extension.
Recovered source draft, pending fresh kernel validation. -/
module
public import GeneralMultibrot.ActualPrimitiveCollapseData
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric
open scoped Classical
open GeneralMultibrot.ActualPrimitiveFiniteCollapse
namespace GeneralMultibrot.ActualPrimitiveLocalCollapse
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 4200000

structure Data (U K:Set ℂ) where
  β:ℂ≃ₜℂ
  disk:U=β ''ball 0 1
  collar:(↥(Ioc (0:ℝ) 1))×↥(frontier U)≃ₜ↥(closure U\K)
  outer:∀u:frontier U,(collar (⟨1,one_pos,le_rfl⟩,u):ℂ)=u
  compact:IsCompact K
  sub:K⊆U
  root:β 0∈K

namespace Data
variable {U K:Set ℂ}(C:Data U K)
def x:ℂ:=C.β 0
local notation "H" => ↥(Ioc (0:ℝ) 1)
local notation "B" => ↥(frontier U)

include C in
theorem open_disk:IsOpen U:=C.disk.symm▸C.β.isOpenMap _ isOpen_ball
theorem closed_disk:closure U=C.β '' (closedBall 0 1):=by
  calc
    closure U=closure (C.β '' (ball 0 1)):=congrArg closure C.disk
    _=C.β '' (closedBall 0 1):=by rw[←C.β.image_closure,closure_ball _ one_ne_zero]
include C in
theorem compact_closed:IsCompact (closure U):=C.closed_disk.symm▸(isCompact_closedBall 0 1).image C.β.continuous
theorem frontier_disk:frontier U=C.β '' (sphere 0 1):=by
  calc
    frontier U=frontier (C.β '' (ball 0 1)):=congrArg frontier C.disk
    _=C.β '' (sphere 0 1):=by rw[←C.β.image_frontier,frontier_ball _ one_ne_zero]
theorem unit(u:B):‖C.β.symm u‖=1:=by
  have hu:(u:ℂ)∈C.β '' (sphere 0 1):=Eq.mp (congrArg (fun S:Set ℂ=>(u:ℂ)∈S) C.frontier_disk) u.2
  obtain ⟨v,hv,he⟩:=hu
  rw[←he,C.β.symm_apply_apply]
  exact mem_sphere_zero_iff_norm.1 hv

def round(t:ℝ)(u:B):ℂ:=C.β ((t:ℂ)*C.β.symm u)

theorem round_outer(u:B):C.round 1 u=u:=by simp[round]
theorem round_center(u:B):C.round 0 u=C.x:=by simp[round,x]

theorem round_norm(t:ℝ)(u:B)(ht:0≤t):
    ‖C.β.symm (C.round t u)‖=t:=by
  simp[round,norm_mul,Real.norm_eq_abs,abs_of_nonneg ht,C.unit u]

theorem round_closed(t:ℝ)(u:B)(ht:t∈Icc 0 1):C.round t u∈closure U:=by
  apply Eq.mpr (congrArg (fun S:Set ℂ=>C.round t u∈S) C.closed_disk)
  exact ⟨(t:ℂ)*C.β.symm u,mem_closedBall_zero_iff.2 (by rw[norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1,C.unit,mul_one];exact ht.2),rfl⟩

theorem round_inside(t:ℝ)(u:B)(ht:t∈Ico 0 1):C.round t u∈U:=by
  apply Eq.mpr (congrArg (fun S:Set ℂ=>C.round t u∈S) C.disk)
  exact ⟨(t:ℂ)*C.β.symm u,mem_ball_zero_iff.2 (by rw[norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1,C.unit,mul_one];exact ht.2),rfl⟩

theorem round_injective(t s:ℝ)(u v:B)(ht:0<t)(hs:0<s)(he:C.round t u=C.round s v):
    t=s∧u=v:=by
  have hN:=congrArg (fun z=>‖C.β.symm z‖) he
  rw[C.round_norm t u ht.le,C.round_norm s v hs.le] at hN
  subst s
  refine ⟨rfl,Subtype.ext (C.β.symm.injective (mul_left_cancel₀ (by exact_mod_cast ht.ne') (C.β.injective he)))⟩

def inside(z:↥(closure U\K)):ℂ:=
  C.round (C.collar.symm z).1 (C.collar.symm z).2

theorem inside_cont:Continuous C.inside:=by
  unfold inside round
  exact C.β.continuous.comp (((Complex.continuous_ofReal.comp (continuous_subtype_val.comp
    (continuous_fst.comp C.collar.symm.continuous)))).mul
    (C.β.symm.continuous.comp (continuous_subtype_val.comp (continuous_snd.comp C.collar.symm.continuous))))

theorem inside_boundary(u:B):
    C.inside ⟨u,u.2.1,fun hu=>u.2.2 (C.open_disk.interior_eq.symm▸C.sub hu)⟩=u:=by
  let v:↥(closure U\K):=⟨u,u.2.1,fun hu=>u.2.2 (C.open_disk.interior_eq.symm▸C.sub hu)⟩
  have he:C.collar (⟨1,one_pos,le_rfl⟩,u)=v:=Subtype.ext (C.outer u)
  change C.round (C.collar.symm v).1 (C.collar.symm v).2=u
  rw[←he,C.collar.symm_apply_apply]
  exact C.round_outer u

def map(z:ℂ):ℂ:=if hz:z∈K then C.x else if hc:z∈closure U then C.inside ⟨z,hc,hz⟩ else z

theorem map_core(z:ℂ)(hz:z∈K):C.map z=C.x:=dif_pos hz
theorem map_inside(z:↥(closure U\K)):C.map z=C.inside z:=by simp only[map,dif_neg z.2.2,dif_pos z.2.1]

theorem map_outer(z:ℂ)(hz:z∉U):C.map z=z:=by
  have hK:z∉K:=fun h=>hz (C.sub h)
  by_cases hc:z∈closure U
  · let u:B:=⟨z,hc,fun hi=>hz (interior_subset hi)⟩
    have hEq:=C.inside_boundary u
    rw[C.map_inside ⟨z,hc,hK⟩]
    exact hEq
  · simp[map,hK,hc]

/-- Uniform small normalized radius near every point of the compact
core follows from compactness of the upper-band product. -/
theorem coord_near_core {r:ℝ}(hr:0<r):
    ∃V:Set ℂ,IsOpen V∧K⊆V∧
      ∀z:↥(closure U\K), (z:ℂ)∈V→((C.collar.symm z).1:ℝ)<r:=by
  let A:Set (H×B):={y|r≤(y.1:ℝ)}
  have hA:IsCompact A:=by
    letI:CompactSpace ↥(Icc r 1):=isCompact_iff_compactSpace.1 isCompact_Icc
    have hb:IsCompact (frontier U):=C.compact_closed.of_isClosed_subset isClosed_frontier frontier_subset_closure
    letI:CompactSpace B:=isCompact_iff_compactSpace.1 hb
    let f:↥(Icc r 1)×B→H×B:=fun y=>(⟨y.1,hr.trans_le y.1.2.1,y.1.2.2⟩,y.2)
    have hf:Continuous f:=((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd
    have he:range f=A:=by
      ext y;constructor
      · rintro ⟨w,rfl⟩;exact w.1.2.1
      · intro hy;exact ⟨(⟨y.1,hy,y.1.2.2⟩,y.2),Prod.ext (Subtype.ext rfl) rfl⟩
    rw[←he];exact isCompact_range hf
  let Q:Set ℂ:=(fun y:H×B=>(C.collar y:ℂ)) ''A
  have hQ:IsCompact Q:=hA.image (continuous_subtype_val.comp C.collar.continuous)
  refine ⟨Qᶜ,hQ.isClosed.isOpen_compl,?_,?_⟩
  · intro z hz
    rintro ⟨y,hy,rfl⟩
    exact (C.collar y).2.2 hz
  · intro z hz
    by_contra! hn
    exact hz ⟨C.collar.symm z,hn,congrArg Subtype.val (C.collar.apply_symm_apply z)⟩

theorem map_continuous:Continuous C.map:=by
  rw[continuous_iff_continuousAt]
  intro z
  by_cases hz:z∈K
  · rw[ContinuousAt,C.map_core z hz,Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ,hδ,hBall⟩:=Metric.continuousAt_iff.1 C.β.continuous.continuousAt ε hε
    obtain ⟨V,hV,hKV,hNear⟩:=C.coord_near_core hδ
    filter_upwards [hV.mem_nhds (hKV hz),C.open_disk.mem_nhds (C.sub hz)] with w hw hWU
    by_cases h:w∈K
    · rw[C.map_core w h,dist_self];exact hε
    · let y:↥(closure U\K):=⟨w,subset_closure hWU,h⟩
      rw[C.map_inside y]
      apply hBall
      have hN:=C.unit (C.collar.symm y).2
      -- The round argument's norm is its true radial coordinate.
      rw[dist_zero_right,norm_mul,norm_real,Real.norm_eq_abs,
        abs_of_nonneg (C.collar.symm y).1.2.1.le,hN,mul_one]
      exact hNear y hw
  · have hOpen:IsOpen Kᶜ:=C.compact.isClosed.isOpen_compl
    have hInside:ContinuousOn C.map (closure U\K):=by
      rw[continuousOn_iff_continuous_restrict]
      exact C.inside_cont.congr (fun z=>(C.map_inside z).symm)
    have hOut:ContinuousOn C.map Uᶜ:=continuousOn_id.congr (fun w hw=>C.map_outer w hw)
    have hUnion:Kᶜ=(closure U\K)∪Uᶜ:=by
      ext w;constructor
      · intro hw
        by_cases he:w∈closure U
        · exact Or.inl ⟨he,hw⟩
        · exact Or.inr (fun h=>he (subset_closure h))
      · rintro (hw|hw);exact hw.2;exact fun he=>hw (C.sub he)
    have hOn:ContinuousOn C.map Kᶜ:=by
      -- Glue the two closed pieces relative to the punctured exterior.
      apply continuousOn_iff_continuous_restrict.2
      let F:↥(Kᶜ)→ℂ:=fun w=>C.map w
      let A:Set ↥(Kᶜ):=Subtype.val⁻¹'closure U
      let B':Set ↥(Kᶜ):=Subtype.val⁻¹'Uᶜ
      have ha:IsClosed A:=isClosed_closure.preimage continuous_subtype_val
      have hb:IsClosed B':=C.open_disk.isClosed_compl.preimage continuous_subtype_val
      have hAll:A∪B'=univ:=by ext w;simp [A,B',show ∀ w:↥(Kᶜ),(w:ℂ)∈closure U∨(w:ℂ)∉U from fun w=>by by_cases h:(w:ℂ)∈U;exact Or.inl (subset_closure h);exact Or.inr h]
      have hA:ContinuousOn F A:=hInside.comp continuous_subtype_val.continuousOn (fun w hw=>⟨hw,w.2⟩)
      have hB:ContinuousOn F B':=hOut.comp continuous_subtype_val.continuousOn (fun _ hw=>hw)
      exact continuousOn_univ.1 (hAll▸(continuousOn_union_iff_of_isClosed ha hb).2 ⟨hA,hB⟩)
    exact hOn.continuousAt (hOpen.mem_nhds hz)

end Data
end GeneralMultibrot.ActualPrimitiveLocalCollapse
