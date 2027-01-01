/-
Private general-degree Multibrot. Global cyclic fibers for the actual
universal strip above a one-hole planar domain. Instead of assuming an
annulus classification or an abstract fundamental-group calculation, lift
the genuine exterior exponential through a compact planar retract that
fixes both comparison segments. This proves the deck group is exactly ℤ.
-/
module
public import GeneralMultibrot.CanonicalSingleHoleRetract
public import GeneralMultibrot.CanonicalOrdinaryInnerCollar
public import GeneralMultibrot.CanonicalBoundedDomainCover
public import GeneralMultibrot.CanonicalPhysicalDomainTopology
public import GeneralMultibrot.TauCeti.Analysis.Convex.Topology

@[expose] public section
open Set Filter Topology Complex Metric Function Bornology
open scoped Real
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalStripAutomorphism (convex_S)
open GeneralMultibrot.CanonicalIdeal (AF add_mem)
open GeneralMultibrot.ExteriorWinding (exterior)
open GeneralMultibrot.BoundedUniversalCoverCore

lemma log_period_int {l : ℂ→ℂ} {h : ℝ}
    (hl : ∀ z∈S h,l (z+1)=l z-2*π*I) {z : ℂ} (hz : z∈S h) (n : ℤ) :
    l (z+n)=l z-(n:ℂ)*(2*π*I) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have e := hl _ (add_mem hz n)
    push_cast at e ih ⊢
    rw [show z+(n:ℂ)+1=z+((n:ℂ)+1) by ring,ih] at e
    linear_combination e
  | pred n ih =>
    have e := hl _ (add_mem hz (-(n:ℤ)-1))
    push_cast at e ih ⊢
    rw [show z+(-(n:ℂ)-1)+1=z+ -(n:ℂ) by ring,ih] at e
    linear_combination -e

/-- The only fibers of the actual marked universal strip over U\K are
horizontal integer translates. No local connectivity of U or K. -/
theorem single_hole_fibers {U K : Set ℂ} {φ θ P : ℂ→ℂ} {h : ℝ}
    (hU : IsOpen U) (hUs : IsSimplyConnected U) (hUb : IsBounded U)
    (hK : IsCompact K) (hKU : K⊆U) (hKne : K.Nonempty)
    (E : ExteriorPair K φ θ) (W : UniversalEnd (U\K) (𝓝ˢ K) θ P h) :
    ∀ z∈S h,∀ w∈S h,P z=P w→∃ n : ℤ,w=z+n := by
  classical
  let Y := U\K
  have hY : IsOpen Y := hU.sdiff hK.isClosed
  have A := W.af
  have D : DCov (S h) P Y := ⟨A.diff,A.maps,A.deriv_ne,
    fun f fd fm a ha b hb he=>A.lift _ isOpen_ball (convex_ball _ _) f fd fm a ha b hb he⟩
  have pC := D.isCov (isOpen_S h) hY
  obtain ⟨l,ld,le,lp⟩ := W.log_mark
  intro z hz w hw he
  have ee : exp (l w)=exp (l z) := by rw [le _ hw,le _ hz,he]
  obtain ⟨n,hn⟩ := exp_eq_exp_iff_exists_int.mp ee
  have hzn : z+(-n:ℤ)∈S h := add_mem hz (-n)
  have hln : l (z+(-n:ℤ))=l w := by
    rw [log_period_int lp hz,hn]
    push_cast
    ring
  let T := segment ℝ z w ∪ segment ℝ z (z+(-n:ℤ))
  have hTs : T⊆S h := union_subset ((convex_S h).segment_subset hz hw)
    ((convex_S h).segment_subset hz hzn)
  have hTc : IsCompact T := (TauCeti.isCompact_segment ℝ z w).union
    (TauCeti.isCompact_segment ℝ z (z+(-n:ℤ)))
  let Q := P '' T
  have hQc : IsCompact Q := hTc.image_of_continuousOn (A.diff.continuousOn.mono hTs)
  have hQU : Q⊆U := fun v hv=>by
    obtain ⟨x,hx,rfl⟩ := hv
    exact (A.maps (hTs hx)).1
  obtain ⟨R,Rc,Rm,Re⟩ := compact_avoiding_retract hU hUs hUb hK hKU hQc hQU hKne
  let H : Set ℂ := {ζ|0<ζ.re}
  have hHo : IsOpen H := isOpen_lt continuous_const continuous_re
  have hHc : Convex ℝ H := (convex_Ioi 0).linear_preimage Complex.reLm
  have hlH : MapsTo l (S h) H := fun v hv=>by
    have e := E.theta_maps (A.maps hv).2
    change 1<‖θ (P v)‖ at e
    rw [← le _ hv,norm_exp] at e
    change 0<(l v).re
    exact Real.exp_lt_exp.mp (by simpa using e)
  have : ContractibleSpace H := hHc.contractibleSpace ⟨l z,hlH hz⟩
  have : LocallyPathConnectedSpace H := hHo.locallyPathConnectedSpace
  have hExp : MapsTo exp H exterior := fun v hv=>by
    change 1<‖exp v‖
    rw [norm_exp,← Real.exp_zero]
    exact Real.exp_lt_exp.mpr hv
  let q : H→Y := fun v=>⟨R (φ (exp v)),Rm (E.phi_maps (hExp v.2))⟩
  have hq : Continuous q := by
    have hc : ContinuousOn (fun v=>R (φ (exp v))) H :=
      Rc.continuousOn.comp (E.phi_diff.continuousOn.comp continuous_exp.continuousOn hExp)
        (fun _ _=>mem_univ _)
    exact (continuousOn_iff_continuous_domRestrict.mp hc).subtype_mk _
  have hzT : z∈T := Or.inl (left_mem_segment ℝ _ _)
  have hback : ∀ v (hv : v∈T),(q ⟨l v,hlH (hTs hv)⟩:ℂ)=P v := by
    intro v hv
    change R (φ (exp (l v)))=P v
    rw [le _ (hTs hv),E.right _ (A.maps (hTs hv)).2]
    exact Re (mem_image_of_mem P hv)
  obtain ⟨L,⟨Lz,Lq⟩,_⟩ := pC.existsUnique_continuousMap_lifts
    (⟨q,hq⟩ : C(H,Y)) ⟨l z,hlH hz⟩ ⟨z,hz⟩ (Subtype.ext (hback z hzT).symm)
  let J : ℂ→ℂ := fun v=>if hv : v∈S h then (L ⟨l v,hlH hv⟩:ℂ) else z
  have Jh (v : ℂ) (hv : v∈S h) : J v=L ⟨l v,hlH hv⟩ := dif_pos hv
  have Jc : ContinuousOn J (S h) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have Hc : Continuous (fun v : S h => (⟨l v,hlH v.2⟩:H)) :=
      (continuousOn_iff_continuous_domRestrict.mp ld.continuousOn).subtype_mk _
    exact (continuous_subtype_val.comp (L.continuous.comp Hc)).congr (fun v=>(Jh v v.2).symm)
  have Jm : MapsTo J (S h) (S h) := fun v hv=>by rw [Jh v hv]; exact (L _).2
  have JP : ∀ v∈T,P (J v)=P v := fun v hv=>by
    rw [Jh v (hTs hv)]
    exact (congrArg Subtype.val (congrFun Lq ⟨l v,hlH (hTs hv)⟩)).trans (hback v hv)
  have Jz : J z=z := by rw [Jh z hz,Lz]
  have homo1 : J w=w := A.uniq (convex_segment (𝕜:=ℝ) z w).isPreconnected
    (Jc.mono ((convex_S h).segment_subset hz hw)) continuousOn_id
    (fun v hv=>Jm ((convex_S h).segment_subset hz hw hv))
    (fun v hv=>JP v (Or.inl hv)) (left_mem_segment ℝ _ _) Jz w (right_mem_segment ℝ _ _)
  have homo2 : J (z+(-n:ℤ))=z+(-n:ℤ) := A.uniq
    (convex_segment (𝕜:=ℝ) z (z+(-n:ℤ))).isPreconnected
    (Jc.mono ((convex_S h).segment_subset hz hzn)) continuousOn_id
    (fun v hv=>Jm ((convex_S h).segment_subset hz hzn hv))
    (fun v hv=>JP v (Or.inr hv)) (left_mem_segment ℝ _ _) Jz _ (right_mem_segment ℝ _ _)
  have hJ : J (z+(-n:ℤ))=J w := by rw [Jh _ hzn,Jh _ hw]; exact congrArg (fun q : H=>(L q:ℂ)) (Subtype.ext hln)
  refine ⟨-n,?_⟩
  rw [homo1,homo2] at hJ
  exact hJ.symm

end GeneralMultibrot.CanonicalFullContinuum
