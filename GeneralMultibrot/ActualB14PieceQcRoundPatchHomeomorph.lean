/-  Genuine global topological round-patch comparison. The piece
homeomorphism is derived from pointwise overlap equalities, while
bounded and unbounded regions are preserved by actual filled disks. -/
module
public import GeneralMultibrot.ActualB14PieceQcRoundPatch
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualNormalizedFilledEnd
namespace GeneralMultibrot.ActualB14PieceQc
set_option maxHeartbeats 3900000
variable {ι:Type*}[Fintype ι]{r ρ:ℝ}(P Q:RoundAtlas ι r)

theorem actual_roundPatch_continuous (hρ:1<ρ)(hρr:ρ<r)(H:ℂ≃ₜℂ)(h:RoundBandAlignment P Q H ρ):
    Continuous (roundPatch P Q H):=by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hA:1/ρ<‖P.A z‖
  · have hU:IsOpen {z:ℂ|1/ρ<‖P.A z‖}:=isOpen_lt continuous_const P.A.continuous.norm
    exact ((Q.A.symm.continuous.comp P.A.continuous).continuousAt).congr
      (eventually_of_mem (hU.mem_nhds hA) (fun x hx=>(roundPatch_extended_outer P Q hρ hρr H h hx).symm))
  · by_cases hB:∃i,‖P.B i z‖<ρ
    · obtain ⟨i,hi⟩:=hB
      have hU:IsOpen {z:ℂ|‖P.B i z‖<ρ}:=isOpen_lt (P.B i).continuous.norm continuous_const
      exact (((Q.B i).symm.continuous.comp (P.B i).continuous).continuousAt).congr
        (eventually_of_mem (hU.mem_nhds hi) (fun x hx=>(roundPatch_extended_inner P Q hρ hρr H h hx).symm))
    · have hA':‖P.A z‖<ρ:=(le_of_not_gt hA).trans_lt ((by
        rw[div_lt_iff₀ (zero_lt_one.trans hρ)];simpa:1/ρ<1).trans hρ)
      have hB':∀i,1/ρ<‖P.B i z‖:=fun i=>((by
        rw[div_lt_iff₀ (zero_lt_one.trans hρ)];simpa:1/ρ<1).trans hρ).trans_le (le_of_not_gt (fun he=>hB ⟨i,he⟩))
      have hU:IsOpen {z:ℂ|‖P.A z‖<ρ∧∀i:ι,1/ρ<‖P.B i z‖}:=by
        rw[show {z:ℂ|‖P.A z‖<ρ∧∀i:ι,1/ρ<‖P.B i z‖}={z:ℂ|‖P.A z‖<ρ}∩⋂i:ι,{z:ℂ|1/ρ<‖P.B i z‖} by ext z;simp]
        exact (isOpen_lt P.A.continuous.norm continuous_const).inter (isOpen_iInter_of_finite fun i=>isOpen_lt continuous_const (P.B i).continuous.norm)
      exact H.continuous.continuousAt.congr (eventually_of_mem (hU.mem_nhds ⟨hA',hB'⟩)
        (fun x hx=>(roundPatch_extended_core P Q hρ hρr H h hx.1.le (fun i=>(hx.2 i).le)).symm))

/-- Actual ambient unit circles force preservation of the two
closed/open disk tests, at every point, not just on the collars. -/
theorem actual_roundBand_core_values (hρ:1<ρ)(H:ℂ≃ₜℂ)(h:RoundBandAlignment P Q H ρ):
    (∀z,‖P.A z‖≤1↔‖Q.A (H z)‖≤1)∧
    ∀i z,‖P.B i z‖<1↔‖Q.B i (H z)‖<1:=by
  have hρ':1/ρ<1:=by rw[div_lt_iff₀ (zero_lt_one.trans hρ)];simpa
  have hA:∀w:ℂ,‖w‖=1→H (P.A.symm w)=Q.A.symm w:=by
    intro w hw
    have he:=h.1 (P.A.symm w) (by rw[P.A.apply_symm_apply,hw];exact hρ'.le)
      (by rw[P.A.apply_symm_apply,hw];exact hρ.le)
    simpa [patchOuter] using he
  have hB':∀(i:ι) (w:ℂ),‖w‖=1→H ((P.B i).symm w)=(Q.B i).symm w:=by
    intro i w hw
    have he:=h.2 i ((P.B i).symm w) (by rw[(P.B i).apply_symm_apply,hw];exact hρ'.le)
      (by rw[(P.B i).apply_symm_apply,hw];exact hρ.le)
    simpa [patchInner] using he
  have hAc:=(actual_ambient_marked_disk_image H P.A Q.A zero_le_one hA).1
  have hBc:∀i, H '' {z:ℂ|‖P.B i z‖<1}={z:ℂ|‖Q.B i z‖<1}:=
    fun i=>(actual_ambient_marked_disk_image H (P.B i) (Q.B i) zero_le_one (hB' i)).2
  constructor
  · intro z
    constructor
    · intro hz
      change H z ∈ {w:ℂ|‖Q.A w‖ ≤ 1}
      rw [←hAc]
      exact mem_image_of_mem H hz
    · intro hz
      change H z ∈ {w:ℂ|‖Q.A w‖ ≤ 1} at hz
      rw [←hAc] at hz
      obtain ⟨x,hx,hxe⟩:=hz
      rw [←H.injective hxe];exact hx
  · intro i z
    constructor
    · intro hz
      change H z ∈ {w:ℂ|‖Q.B i w‖ < 1}
      rw [←hBc i]
      exact mem_image_of_mem H hz
    · intro hz
      change H z ∈ {w:ℂ|‖Q.B i w‖ < 1} at hz
      rw [←hBc i] at hz
      obtain ⟨x,hx,hxe⟩:=hz
      rw [←H.injective hxe];exact hx

/-- Actual global inverse of the patch, with the SAME exact
ambient inverse and chart inverses. -/
theorem actual_roundPatch_inverse (hρ:1<ρ)(hρr:ρ<r)(H:ℂ≃ₜℂ)(h:RoundBandAlignment P Q H ρ):
    LeftInverse (roundPatch Q P H.symm) (roundPatch P Q H):=by
  intro z
  have hr:=hρ.trans hρr
  by_cases hA:1<‖P.A z‖
  · rw[roundPatch_outer P Q H hA]
    have hA':1<‖Q.A (patchOuter P Q z)‖:=by simpa [patchOuter] using hA
    rw[roundPatch_outer Q P H.symm hA']
    simp[patchOuter]
  · by_cases hB:∃i,‖P.B i z‖<1
    · obtain ⟨i,hi⟩:=hB
      rw[roundPatch_inner P Q hr H hi]
      have hi':‖Q.B i (patchInner P Q i z)‖<1:=by simpa [patchInner] using hi
      rw[roundPatch_inner Q P hr H.symm hi']
      simp[patchInner]
    · have hA':‖P.A z‖≤1:=le_of_not_gt hA
      have hB':∀i,1≤‖P.B i z‖:=by simpa only[not_exists,not_lt] using hB
      rw[roundPatch_core P Q H hA' hB']
      have he:=actual_roundBand_core_values P Q hρ H h
      have hAc:‖Q.A (H z)‖≤1:=(he.1 z).1 hA'
      have hBc:∀i,1≤‖Q.B i (H z)‖:=fun i=>le_of_not_gt (fun hBad=>(not_lt_of_ge (hB' i)) ((he.2 i z).2 hBad))
      rw[roundPatch_core Q P H.symm hAc hBc,H.symm_apply_apply]

def actual_roundPatch_homeomorph (hρ:1<ρ)(hρr:ρ<r)(H:ℂ≃ₜℂ)(h:RoundBandAlignment P Q H ρ):ℂ≃ₜℂ where
  toFun:=roundPatch P Q H
  invFun:=roundPatch Q P H.symm
  left_inv:=actual_roundPatch_inverse P Q hρ hρr H h
  right_inv:=fun z => actual_roundPatch_inverse Q P hρ hρr H.symm (roundBandAlignment_symm P Q H h) z
  continuous_toFun:=actual_roundPatch_continuous P Q hρ hρr H h
  continuous_invFun:=actual_roundPatch_continuous Q P hρ hρr H.symm (roundBandAlignment_symm P Q H h)

/-- The real open normalized piece is preserved, because outer
and inner tails preserve their actual chart values and the core
preserves the literal unit-disk tests. -/
theorem actual_roundPatch_maps_piece (hρ:1<ρ)(hρr:ρ<r)(H:ℂ≃ₜℂ)(h:RoundBandAlignment P Q H ρ):
    MapsTo (roundPatch P Q H) (pieDomain P.A P.B r) (pieDomain Q.A Q.B r):=by
  have hr:=hρ.trans hρr
  have hr':1/r<1:=by rw[div_lt_iff₀ (zero_lt_one.trans hr)];simpa
  intro z hz
  by_cases hA:1<‖P.A z‖
  · rw[roundPatch_outer P Q H hA]
    have hEq:Q.A (patchOuter P Q z)=P.A z:=Q.A.apply_symm_apply _
    refine ⟨by rw[hEq];exact hz.1,?_⟩
    intro i
    by_contra hi
    have hBad:=Q.nest i (patchOuter P Q z) ((le_of_not_gt hi).trans_lt (hr'.trans hr))
    rw[hEq] at hBad
    linarith
  · by_cases hB:∃i,‖P.B i z‖<1
    · obtain ⟨i,hi⟩:=hB
      rw[roundPatch_inner P Q hr H hi]
      have hEq:Q.B i (patchInner P Q i z)=P.B i z:=(Q.B i).apply_symm_apply _
      have hSmall:‖Q.B i (patchInner P Q i z)‖<r:=by rw[hEq];exact hi.trans hr
      refine ⟨(Q.nest i _ hSmall).trans_lt (hr'.trans hr),?_⟩
      intro j
      by_cases he:j=i
      · subst j;rw[hEq];exact hz.2 i
      · exact (hr'.trans hr).trans_le (Q.sib i j (Ne.symm he) _ hSmall)
    · have hA':‖P.A z‖≤1:=le_of_not_gt hA
      have hB':∀i,1≤‖P.B i z‖:=by simpa only[not_exists,not_lt] using hB
      rw[roundPatch_core P Q H hA' hB']
      have he:=actual_roundBand_core_values P Q hρ H h
      exact ⟨((he.1 z).1 hA').trans_lt hr,fun i=>hr'.trans_le (le_of_not_gt (fun hBad=>(not_lt_of_ge (hB' i)) ((he.2 i z).2 hBad)))⟩

end GeneralMultibrot.ActualB14PieceQc
