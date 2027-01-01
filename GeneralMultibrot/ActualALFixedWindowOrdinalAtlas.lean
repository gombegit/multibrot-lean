/- On one fixed rational good-window stratum, all physical roots in
the window persist simultaneously. Finite intersection in the filter,
not a countable selection of separately moving arc times. -/
module
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Order.Filter.Finite
public import Mathlib.Data.Finset.Sort
@[expose] public section
noncomputable section
open Set Filter Topology Function
namespace GeneralMultibrot.ActualALFixedWindowOrdinalAtlas
set_option maxHeartbeats 600000

theorem actual_fixed_window_branch_membership {R:Type}[Finite R]
    (V:Set ℝ)(hVo:IsOpen V){x l r:ℝ}(hx:x∈V)(hlr:l<r)
    (H:R→ℝ→ℝ)(hH:∀i,ContinuousOn (H i) V)
    (hEnds:∀i,H i x≠l∧H i x≠r):
    ∃U:Set ℝ,IsOpen U∧x∈U∧U⊆V∧
      ∀y∈U,∀i,H i y∈Icc l r↔H i x∈Icc l r:=by
  have hLoc(i:R):∀ᶠ y in 𝓝 x,H i y∈Icc l r↔H i x∈Icc l r:=by
    have hc:ContinuousAt (H i) x:=(hH i).continuousAt (hVo.mem_nhds hx)
    rcases lt_trichotomy (H i x) l with hL|hL|hL
    · filter_upwards [hc.eventually_lt continuousAt_const hL] with y hy
      exact iff_of_false (fun h=>not_lt_of_ge h.1 hy) (fun h=>not_lt_of_ge h.1 hL)
    · exact False.elim ((hEnds i).1 hL)
    · rcases lt_trichotomy (H i x) r with hR|hR|hR
      · filter_upwards [continuousAt_const.eventually_lt hc hL,hc.eventually_lt continuousAt_const hR] with y hyl hyr
        exact iff_of_true ⟨hyl.le,hyr.le⟩ ⟨hL.le,hR.le⟩
      · exact False.elim ((hEnds i).2 hR)
      · filter_upwards [continuousAt_const.eventually_lt hc hR] with y hy
        exact iff_of_false (fun h=>not_lt_of_ge h.2 hy) (fun h=>not_lt_of_ge h.2 hR)
  have hAll:∀ᶠ y in 𝓝 x,∀i,H i y∈Icc l r↔H i x∈Icc l r:=eventually_all.2 hLoc
  obtain ⟨U,hU,hOpen,hxU⟩:=mem_nhds_iff.1 hAll
  exact ⟨U∩V,hOpen.inter hVo,⟨hxU,hx⟩,inter_subset_right,fun y hy=>hU hy.1⟩

/-- Once the same finite subset of branches persists, its sorted
rank enumeration is one fixed function. Its order is independent of
the new transverse label. -/
theorem actual_fixed_window_rank_atlas {R:Type}[Finite R]
    (U:Set ℝ){x l r:ℝ}(hx:x∈U)(H:R→ℝ→ℝ)
    (hAt:Injective (fun i:R=>H i x))
    (hOrd:∀y∈U,∀i j,H i x<H j x→H i y<H j y)
    (hStay:∀y∈U,∀i,H i y∈Icc l r↔H i x∈Icc l r):
    ∃n:ℕ,∃a:Fin n→R,
      (∀i,H (a i) x∈Icc l r)∧
      (∀i:R,H i x∈Icc l r→∃k,a k=i)∧
      ∀y∈U,StrictMono (fun k=>H (a k) y)∧
        ∀z:ℝ,(z∈Icc l r∧∃i:R,H i y=z)↔∃k,H (a k) y=z:=by
  classical
  letI:Fintype R:=Fintype.ofFinite R
  let T:Finset R:=Finset.univ.filter fun i=>H i x∈Icc l r
  let S:Finset ℝ:=T.image fun i=>H i x
  let n:=S.card
  let E:Fin n↪o ℝ:=S.orderEmbOfFin rfl
  have hRep(k:Fin n):∃i:R,i∈T∧H i x=E k:=by
    have hk:E k∈S:=Finset.orderEmbOfFin_mem _ _ _
    exact Finset.mem_image.1 hk
  let a:Fin n→R:=fun k=>(hRep k).choose
  have ha(k:Fin n):a k∈T∧H (a k) x=E k:=(hRep k).choose_spec
  have hA(k:Fin n):H (a k) x∈Icc l r:=(Finset.mem_filter.1 (ha k).1).2
  have hSurj(i:R)(hi:H i x∈Icc l r):∃k:Fin n,a k=i:=by
    have hiT:i∈T:=Finset.mem_filter.2 ⟨Finset.mem_univ _,hi⟩
    have hiS:H i x∈S:=Finset.mem_image.2 ⟨i,hiT,rfl⟩
    have hR:range E=(S:Set ℝ):=Finset.range_orderEmbOfFin S rfl
    obtain ⟨k,hk⟩:=show H i x∈range E from hR.symm ▸ hiS
    exact ⟨k,hAt ((ha k).2.trans hk)⟩
  refine ⟨n,a,hA,hSurj,?_⟩
  intro y hy
  refine ⟨fun i j hij=>hOrd y hy _ _ (by rw [(ha i).2,(ha j).2];exact E.strictMono hij),?_⟩
  intro z
  constructor
  · rintro ⟨hz,i,hi⟩
    have hxI:H i x∈Icc l r:=(hStay y hy i).1 (hi.symm ▸ hz)
    obtain ⟨k,rfl⟩:=hSurj i hxI
    exact ⟨k,hi⟩
  · rintro ⟨k,rfl⟩
    exact ⟨(hStay y hy (a k)).2 (hA k),a k,rfl⟩
end GeneralMultibrot.ActualALFixedWindowOrdinalAtlas
