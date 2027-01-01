/-
Private general-degree Multibrot. Complete genuine upper-end circle
parameter and finite sorted safe standard radial cuts, one per actual
old gate; no abstract selection of the geometric cut count.
-/
module
public import GeneralMultibrot.ActualAnnularGateCuts
public import GeneralMultibrot.ActualOldCellGateNonempty
public import GeneralMultibrot.FiniteCircularOrderLift
public import GeneralMultibrot.CanonicalAnnularCutPartition

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualAnnularGateCuts
open GeneralMultibrot.BoundedUniversalCoverCore GeneralMultibrot.BoundedLocalBranches
open GeneralMultibrot.AnnularCollarCover GeneralMultibrot.AnnularTurnLift
open GeneralMultibrot.ActualJordanAnnularUpperEnd GeneralMultibrot.ActualJordanAnnularOuterLift
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualShiftedRayModel
open GeneralMultibrot.ActualGlobalGateCapIncidence GeneralMultibrot.ActualGlobalGateCount GeneralMultibrot.ActualOldCellGateNonempty
open GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualOldStarMarks
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.BoundedCoverWidth
noncomputable section
namespace GeneralMultibrot.ActualAnnularOrderedGateCuts
set_option maxHeartbeats 2200000

/-- Genuine outer Jordan boundary parameter has exactly integer
fibers. It is the actual annular upper limit, not an arbitrary
boundary orientation. -/
theorem actual_upper_boundary_exact_fibers {U K:Set ℂ} {R:ℂ→ℂ} {h:ℝ}
    (hh:0<h) (L:JordanOuterLift U K R h) :
    ∃ Q:ℝ→ℂ,Continuous Q∧(∀s,Q s∈frontier U)∧
      (∀z∈frontier U,∃s,Q s=z)∧
      (∀s:ℝ,Tendsto R (𝓝[verticalStrip h] ((h:ℂ)+(s:ℂ)*I)) (𝓝 (Q s)))∧
      (∀s t:ℝ,Q s=Q t↔∃n:ℤ,t=s+n) := by
  obtain ⟨u,huc,hum,hus,hup,hT,hF,hS⟩:=actual_jordan_annular_upper_boundary hh L
  let Q:=fun s:ℝ=>L.g (phaseAngle (u s))
  have hNorm(s:ℝ):phaseAngle (u s)∈closedBall (0:ℂ) 1:=by
    simp [mem_closedBall,norm_phaseAngle]
  have hc:Continuous Q:=L.gcont.comp_continuous ((show Continuous phaseAngle by unfold phaseAngle;fun_prop).comp huc) hNorm
  have hPer:Periodic (fun s=>u s-s) (1:ℝ):=by
    intro s;change u (s+1)-(s+1)=u s-s;rw [hup];ring
  have hU(s:ℝ)(n:ℤ):u (s+n)=u s+n:=by
    have he:=hPer.int_mul n s
    simp only [mul_one] at he
    change u (s+n)-(s+n)=u s-s at he
    linarith
  refine ⟨Q,hc,hF,hS,hT,fun s t=>?_⟩
  constructor
  · intro he
    have hPh:phaseAngle (u t)=phaseAngle (u s):=congrArg Subtype.val (L.e.injective (by
      apply Subtype.ext
      change ((L.e ⟨phaseAngle (u t),hNorm t⟩:closure U):ℂ)=((L.e ⟨phaseAngle (u s),hNorm s⟩:closure U):ℂ)
      rw [L.eEq,L.eEq]
      exact he.symm))
    obtain ⟨n,hn⟩:=phaseAngle_eq_iff.1 hPh
    exact ⟨n,hum.injective (hn.trans (hU s n).symm)⟩
  · rintro ⟨n,rfl⟩
    simp only [Q,hU,phaseAngle_add_int]

/-- Sorting finitely many genuinely distinct normalized phases
gives a one-turn consecutive enumeration and its exact bijective
labeling. -/
theorem sorted_cut_labels {ι:Type*} [Finite ι] [Nonempty ι]
    {B:ι→ℝ} (hB:∀i,B i∈Ico (0:ℝ) 1) (hi:Injective B) :
    ∃(r:ℕ→ℝ)(e:Fin (Nat.card ι)≃ι),
      (∀i< Nat.card ι,r i<r (i+1))∧r (Nat.card ι)=r 0+1∧
      (∀i:Fin (Nat.card ι),r i=B (e i)) := by
  classical
  letI:Fintype ι:=Fintype.ofFinite ι
  let m:=Nat.card ι
  let F:=Finset.univ.image B
  have hm:0<m:=Nat.card_pos
  have hFC:F.card=m:=by rw [Finset.card_image_of_injective _ hi,Finset.card_univ];exact Nat.card_eq_fintype_card.symm
  let E:=F.orderEmbOfFin hFC
  have hER:range E=(F:Set ℝ):=Finset.range_orderEmbOfFin F hFC
  have hSource(i:Fin m):∃g:ι,E i=B g:=by
    have hM:E i∈F:=F.orderEmbOfFin_mem hFC i
    obtain ⟨g,_,hg⟩:=Finset.mem_image.1 hM
    exact ⟨g,hg.symm⟩
  choose g hg using hSource
  have hgi:Injective g:=by
    intro i j he
    apply E.injective
    rw [hg,hg,he]
  have hgs:Surjective g:=by
    intro j
    have hM:B j∈(F:Set ℝ):=Finset.mem_image.2 ⟨j,Finset.mem_univ _,rfl⟩
    obtain ⟨i,he⟩:=hER.symm ▸ hM
    exact ⟨i,hi ((hg i).symm.trans he)⟩
  let e:=Equiv.ofBijective g ⟨hgi,hgs⟩
  let r:=fun i:ℕ=>if h:i<m then E ⟨i,h⟩ else E ⟨0,hm⟩+1
  have hr(i:Fin m):r i=B (e i):=by
    change (if h:i.val<m then E ⟨i.val,h⟩ else E ⟨0,hm⟩+1)=B (g i)
    rw [dif_pos i.isLt]
    exact hg i
  refine ⟨r,e,?_,?_,hr⟩
  · intro i hi'
    change i<m at hi'
    by_cases hj:i+1<m
    · simp only [r,hi',hj,dite_true]
      exact E.strictMono (show (⟨i,hi'⟩:Fin m)<⟨i+1,hj⟩ from Nat.lt_succ_self i)
    · simp only [r,hi',hj,dite_true,dite_false]
      linarith [(hB (g ⟨i,hi'⟩)).2,(hB (g ⟨0,hm⟩)).1,hg ⟨i,hi'⟩,hg ⟨0,hm⟩]
  · change r m=r 0+1
    simp [r,hm]

/-- Ordered safe physical cuts and actual angular samples of the
corresponding gate caps. Radial accessibility at the lower end
remains valid after genuine integer deck normalization. -/
theorem actual_ordered_gate_cuts {d:ℕ} (hd:2≤d) {c a:ℂ}
    (hc:c∈multibrotSet d) {H:ℝ} (hH:0<H) {X:Set ℂ} (hX:X.Finite)
    (hOld:∀x∈X,∃n,ExactPeriodicPoint d c x n∧1<‖cycleMultiplier d c x n‖)
    (hTwo:∃u v:ℝ,u∈oldAngles hd c X∧v∈oldAngles hd c X∧phaseAngle u≠phaseAngle v)
    (hJ:TauCeti.IsJordanDomain (cell d hd c X H a))
    {K:Set ℂ} (hK:IsCompact K) {R:ℂ→ℂ} {h:ℝ}
    (A:AnnularStripCover h (cell d hd c X H a\K) R)
    (hs:∀y∈cell d hd c X H a\K,∃z∈verticalStrip h,R z=y)
    (hf:∀z∈verticalStrip h,∀w∈verticalStrip h,R z=R w→∃n:ℤ,w=z+(n:ℂ)*I)
    (hLow:∀O∈𝓝ˢ K,∃ε>0,∀z∈verticalStrip h,z.re<ε→R z∈O)
    (L:JordanOuterLift (cell d hd c X H a) K R h)
    {Bad:Set ℂ} (hBad:Bad.Finite) :
    let Ω:=cell d hd c X H a
    let G:=↥(gatePairs hd c X Ω H)
    let m:=Nat.card G
    ∃(Q:ℝ→ℂ)(r:ℕ→ℝ)(e:Fin m≃G)(θ:G→ℝ)(l:Fin m→ℂ),
      0<m∧Continuous Q∧(∀s,Q s∈frontier Ω)∧(∀z∈frontier Ω,∃s,Q s=z)∧
      (∀s:ℝ,Tendsto R (𝓝[verticalStrip h] ((h:ℂ)+(s:ℂ)*I)) (𝓝 (Q s)))∧
      (∀s t:ℝ,Q s=Q t↔∃n:ℤ,t=s+n)∧
      (∀i<m,r i<r (i+1))∧r m=r 0+1∧
      (∀g,θ g∈Ioo g.1.1 g.1.2)∧
      (∀i:Fin m,Q (r i)=physicalStrip hd c (H,θ (e i)))∧
      (∀i:Fin m,l i∈K\Bad∧Tendsto (fun t:ℝ=>R ((t:ℂ)+(r i:ℂ)*I)) (𝓝[>] 0) (𝓝 (l i))) := by
  classical
  dsimp only
  let Ω:=cell d hd c X H a
  let G:=↥(gatePairs hd c X Ω H)
  let m:=Nat.card G
  letI:Finite G:=gate_pairs_finite hd hc hX hOld Ω H
  letI:Nonempty G:=by obtain ⟨g,hg⟩:=actual_jordan_old_cell_has_gate hd hc hX hOld hTwo hH hJ;exact ⟨⟨g,hg⟩⟩
  obtain ⟨Q,hQc,hQF,hQS,hQT,hQfib⟩:=actual_upper_boundary_exact_fibers A.pos L
  have hEach(g:G):∃s:ℝ,∃θ∈Ioo g.1.1 g.1.2,Q s=physicalStrip hd c (H,θ)∧
      ∃l∈K\Bad,Tendsto (fun t:ℝ=>R ((t:ℂ)+(s:ℂ)*I)) (𝓝[>] 0) (𝓝 l):=by
    obtain ⟨s,⟨⟨t,θ⟩,⟨ht,hθ⟩,he⟩,l,hl,hL⟩:=actual_gate_safe_radial_cut hd hc hH hX hOld hK A hs hf hLow hQc hQF hQS hQT hBad g
    change t=H at ht
    subst t
    exact ⟨s,θ,hθ,he.symm,l,hl,hL⟩
  choose s θ hθ hEq l hl hT using hEach
  let B:=fun g:G=>s g-⌊s g⌋
  have hB(g:G):B g∈Ico (0:ℝ) 1:=⟨Int.fract_nonneg _,Int.fract_lt_one _⟩
  have hBQ(g:G):Q (B g)=Q (s g):=(hQfib _ _).2 ⟨⌊s g⌋,(Int.fract_add_floor (s g)).symm⟩
  have hBi:Injective B:=by
    intro g j he
    by_contra hne
    have hp:physicalStrip hd c (H,θ g)=physicalStrip hd c (H,θ j):=
      (hEq g).symm.trans ((hBQ g).symm.trans ((congrArg Q he).trans ((hBQ j).trans (hEq j))))
    obtain ⟨_,n,hn⟩:=(physicalStrip_fibers hd hc hH hH).1 hp
    have hph:phaseAngle (θ j)=phaseAngle (θ g):=phaseAngle_eq_iff.2 ⟨n,hn⟩
    exact disjoint_left.1 (gate_open_phase_disjoint hd c X Ω H hne) ⟨θ g,hθ g,rfl⟩ ⟨θ j,hθ j,hph⟩
  obtain ⟨r,e,hr,hrm,hre⟩:=sorted_cut_labels hB hBi
  refine ⟨Q,r,e,θ,fun i=>l (e i),Nat.card_pos,hQc,hQF,hQS,hQT,hQfib,hr,hrm,hθ,?_,?_⟩
  · intro i
    rw [hre,hBQ,hEq]
  · intro i
    refine ⟨hl (e i),?_⟩
    apply (hT (e i)).congr'
    filter_upwards [Ioo_mem_nhdsGT A.pos] with t ht
    rw [hre]
    let n:ℤ:=-⌊s (e i)⌋
    have hv:((t:ℂ)+(s (e i):ℂ)*I)∈verticalStrip h:=by simpa [verticalStrip] using ht
    rw [show (t:ℂ)+(B (e i):ℂ)*I=((t:ℂ)+(s (e i):ℂ)*I)+(n:ℂ)*I by
      change (t:ℂ)+((s (e i)-(⌊s (e i)⌋:ℝ):ℝ):ℂ)*I=(t:ℂ)+(s (e i):ℂ)*I+((-⌊s (e i)⌋:ℤ):ℂ)*I
      push_cast;ring]
    exact (strip_period_int A.period hv n).symm

end GeneralMultibrot.ActualAnnularOrderedGateCuts
