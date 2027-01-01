/- Exact numeric height uniqueness for two genuine complete cyclic
coverings of the same annulus. The deck sign is immaterial: reversing
the two ends preserves strip height. No boundary extension is assumed. -/
module
public import GeneralMultibrot.ActualJordanRingHeight
public import GeneralMultibrot.AnnularCollarCover
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.BoundedCoverWidth GeneralMultibrot.BoundedLocalBranches
open GeneralMultibrot.AnnularTurnLift GeneralMultibrot.AnnularMarking GeneralMultibrot.AnnularCollarCover
namespace GeneralMultibrot.ActualCompleteStripHeightUniqueness
set_option maxHeartbeats 2000000

theorem actual_complete_strip_height_le {X:Set ℂ}{P Q:ℂ→ℂ}{h k:ℝ}
    (A:AnnularStripCover h X P)(B:AnnularStripCover k X Q)
    (hQs:∀y∈X,∃z∈verticalStrip k,Q z=y)
    (hQf:∀z∈verticalStrip k,∀w∈verticalStrip k,Q z=Q w→∃n:ℤ,w=z+(n:ℂ)*I):
    h≤k:=by
  let s:ℂ:=((h/2:ℝ):ℂ)
  have hs:s∈verticalStrip h:=by
    change 0<h/2∧h/2<h
    constructor <;> linarith [A.pos]
  obtain ⟨a,ha,hbase⟩:=hQs _ (A.maps hs)
  obtain ⟨T,hTc,hTm,hTE,hTbase⟩:=exists_continuous_lift B A.holo.continuousOn A.maps hs ha hbase
  obtain ⟨R,hRc,hRm,hRE,hRbase⟩:=exists_continuous_lift A B.holo.continuousOn B.maps ha hs hbase.symm
  have hRT:EqOn (R∘T) id (verticalStrip h):=by
    refine lift_unique_on A (strip_convex h).isPreconnected
      (hRc.comp hTc hTm) continuous_id.continuousOn (hRm.comp hTm) (mapsTo_id _) ?_ hs ?_
    · intro z hz
      simp only [Function.comp_apply,id_eq]
      rw [hRE _ (hTm hz),hTE _ hz]
    · simp [hTbase,hRbase]
  have hTi:InjOn T (verticalStrip h):=by
    intro z hz w hw heq
    calc
      z=R (T z):=(hRT hz).symm
      _=R (T w):=congrArg R heq
      _=w:=hRT hw
  have hshift:MapsTo (fun z:ℂ=>z+I) (verticalStrip h) (verticalStrip h):=
    fun z hz=>by simpa using strip_add_real_deck hz 1
  have heq:Q (T s)=Q (T (s+I)):=by rw [hTE _ hs,hTE _ (hshift hs),A.period _ hs]
  obtain ⟨n,hn⟩:=hQf _ (hTm hs) _ (hTm (hshift hs)) heq
  have hn0:n≠0:=by
    intro hzero
    have he:=hTi (hshift hs) hs (by simpa [hzero] using hn)
    exact I_ne_zero (by linear_combination he)
  have hp:EqOn (fun z=>T (z+I)) (fun z=>T z+(n:ℂ)*I) (verticalStrip h):=by
    refine lift_unique_on B (strip_convex h).isPreconnected
      (hTc.comp (by fun_prop) hshift) (hTc.add continuousOn_const)
      (hTm.comp hshift) (fun z hz=>strip_add_int_deck (hTm hz) n) ?_ hs hn
    intro z hz
    rw [hTE _ (hshift hz),A.period _ hz,
      strip_period_int B.period (hTm hz) n,hTE _ hz]
  have hTd:DifferentiableOn ℂ T (verticalStrip h):=fun z hz=>
    (lift_hasDerivAt B A.holo hTc hTm hTE hz).differentiableAt.differentiableWithinAt
  by_cases hpos:0<n
  · have hnR:0<(n:ℝ):=by exact_mod_cast hpos
    have hn1:1≤(n:ℝ):=by exact_mod_cast (show 1≤n by omega)
    have H:=strip_degree_bound A.pos hnR hTd hTm (fun z hz=>by simpa only [Complex.ofReal_intCast] using hp hz)
    nlinarith [mul_nonneg (sub_nonneg.mpr hn1) A.pos.le]
  · have hnR:0<(-n:ℤ):=by omega
    have hnReal:0<((-n:ℤ):ℝ):=by exact_mod_cast hnR
    have hn1:1≤((-n:ℤ):ℝ):=by exact_mod_cast (show 1≤-n by omega)
    let U:ℂ→ℂ:=fun z=>(k:ℂ)-T z
    have hUd:DifferentiableOn ℂ U (verticalStrip h):=(show DifferentiableOn ℂ (fun _:ℂ=>(k:ℂ)) (verticalStrip h) from differentiableOn_const _).sub hTd
    have hUm:MapsTo U (verticalStrip h) (verticalStrip k):=by
      intro z hz
      have hm:=hTm hz
      change 0<(T z).re∧(T z).re<k at hm
      change 0<((k:ℂ)-T z).re∧((k:ℂ)-T z).re<k
      rw [sub_re,ofReal_re]
      constructor <;> linarith
    have hUp:∀z∈verticalStrip h,U (z+I)=U z+(((-n:ℤ):ℝ):ℂ)*I:=by
      intro z hz
      dsimp [U]
      have H:T (z+I)=T z+(n:ℂ)*I:=hp hz
      rw [H]
      push_cast
      ring
    have H:=strip_degree_bound A.pos hnReal hUd hUm hUp
    nlinarith [mul_nonneg (sub_nonneg.mpr hn1) A.pos.le]

theorem actual_complete_strip_height_eq {X:Set ℂ}{P Q:ℂ→ℂ}{h k:ℝ}
    (A:AnnularStripCover h X P)(B:AnnularStripCover k X Q)
    (hPs:∀y∈X,∃z∈verticalStrip h,P z=y)
    (hQs:∀y∈X,∃z∈verticalStrip k,Q z=y)
    (hPf:∀z∈verticalStrip h,∀w∈verticalStrip h,P z=P w→∃n:ℤ,w=z+(n:ℂ)*I)
    (hQf:∀z∈verticalStrip k,∀w∈verticalStrip k,Q z=Q w→∃n:ℤ,w=z+(n:ℂ)*I):
    h=k:=le_antisymm (actual_complete_strip_height_le A B hQs hQf)
      (actual_complete_strip_height_le B A hPs hPf)

end GeneralMultibrot.ActualCompleteStripHeightUniqueness
