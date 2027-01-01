/- Extend each genuine noncritical little-cycle tail to a global
analytic QC chart on an open collar of its full compact phase,
then transport one aligned return comparison along every phase.
Contact agreement between different phase charts is deliberately
not postulated or inferred merely from this extension. -/
module
public import GeneralMultibrot.ActualAKLSPhysicalModelEquality
public import GeneralMultibrot.ActualLittlePhaseHomeomorph
public import GeneralMultibrot.ActualAnalyticDiskQCExtension
public import GeneralMultibrot.ActualReturnDiskNormalForm

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualLittlePhaseHomeomorph GeneralMultibrot.ActualLittleConnected
open GeneralMultibrot.ActualPreimageFullness GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.ActualReturnDiskNormalForm GeneralMultibrot.ActualLittleFillProperties
open GeneralMultibrot.RigidityLocalQC GeneralMultibrot.ActualAnalyticDiskQCExtension
open GeneralMultibrot.ActualAKLSQCLocalDistortion GeneralMultibrot.ActualMarkedPreimageIsolation
namespace GeneralMultibrot.ActualAKLSFinitePhaseComparisons
set_option maxHeartbeats 4000000

/-- A genuine univalent map on a full bounded simply connected domain
has a global QC extension agreeing on a neighborhood of a specified
compact subset. The image need not be bounded on the original domain. -/
theorem actual_globalize_compact_univalent {U K:Set ℂ}(hU:IsOpen U)
    (hUs:IsSimplyConnected U)(hUb:Bornology.IsBounded U)
    (hK:IsCompact K)(hKn:K.Nonempty)(hSub:K⊆U)
    {g:ℂ→ℂ}(hg:DifferentiableOn ℂ g U)(hgi:InjOn g U):
    ∃G:ℂ→ℂ,∃b:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic G b∧
      ∃W:Set ℂ,IsOpen W∧K⊆W∧W⊆U∧EqOn G g W:=by
  obtain ⟨a,ha⟩:=hKn
  obtain ⟨D⟩:=actual_disk_coordinates hU hUs hUb (hSub ha)
  obtain ⟨v,hv,hmax⟩:=hK.exists_isMaxOn ⟨a,ha⟩ (D.ψd.continuousOn.norm.mono hSub)
  let s:ℝ:=(‖D.ψ v‖+1)/2
  have hvN:‖D.ψ v‖<1:=mem_ball_zero_iff.1 (D.ψb.mapsTo (hSub hv))
  have hs:0<s:=by dsimp [s];linarith [norm_nonneg (D.ψ v)]
  have hs1:s<1:=by dsimp [s];linarith
  have hSmall(z:ℂ)(hz:z∈K):‖D.ψ z‖<s:=by
    have h:=hmax hz
    change ‖D.ψ z‖≤‖D.ψ v‖ at h
    dsimp [s];linarith
  let r:ℝ:=(1+s⁻¹)/2
  have hr:1<r:=by dsimp [r];linarith [(one_lt_inv₀ hs).2 hs1]
  have hsr:s*r<1:=by
    dsimp [r]
    have he:s*((1+s⁻¹)/2)=(s+1)/2:=by field_simp [hs.ne'] <;> ring
    rw [he];linarith
  let r':ℝ:=(1+r)/2
  have hr':1<r':=by dsimp [r'];linarith
  have hr'r:r'<r:=by dsimp [r'];linarith
  let m:ℂ→ℂ:=fun z=>D.φ ((s:ℂ)*z)
  let q:ℂ→ℂ:=g∘m
  have hsC:(s:ℂ)≠0:=by exact_mod_cast hs.ne'
  have hScale:MapsTo (fun z:ℂ=>(s:ℂ)*z) (ball (0:ℂ) r) (ball 0 1):=by
    intro z hz
    rw [mem_ball_zero_iff,norm_mul,norm_real,Real.norm_of_nonneg hs.le]
    exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hz) hs).trans hsr
  have hmMap:MapsTo m (ball (0:ℂ) r) U:=D.φb.mapsTo.comp hScale
  have hm:DifferentiableOn ℂ m (ball (0:ℂ) r):=
    D.φd.comp ((differentiableOn_const (s:ℂ)).mul differentiableOn_id) hScale
  have hmi:InjOn m (ball (0:ℂ) r):=fun z hz w hw he=>
    mul_left_cancel₀ hsC (D.φb.injOn (hScale hz) (hScale hw) he)
  have hq:DifferentiableOn ℂ q (ball (0:ℂ) r):=hg.comp hm hmMap
  have hqi:InjOn q (ball (0:ℂ) r):=hgi.comp hmi hmMap
  obtain ⟨A,hA⟩:=((isCompact_closedBall (0:ℂ) r').image_of_continuousOn
    (hm.continuousOn.mono (closedBall_subset_ball hr'r))).isBounded.subset_ball (0:ℂ)
  obtain ⟨B,hB⟩:=((isCompact_closedBall (0:ℂ) r').image_of_continuousOn
    (hq.continuousOn.mono (closedBall_subset_ball hr'r))).isBounded.subset_ball (0:ℂ)
  let ρ:=max 2 (max A B)
  have hρ:1<ρ:=(by norm_num:(1:ℝ)<2).trans_le (le_max_left _ _)
  have hmM:MapsTo m (ball (0:ℂ) r') (ball 0 ρ):=
    fun z hz=>ball_subset_ball ((le_max_left A B).trans (le_max_right _ _))
      (hA (mem_image_of_mem _ (ball_subset_closedBall hz)))
  have hqM:MapsTo q (ball (0:ℂ) r') (ball 0 ρ):=
    fun z hz=>ball_subset_ball ((le_max_right A B).trans (le_max_right _ _))
      (hB (mem_image_of_mem _ (ball_subset_closedBall hz)))
  obtain ⟨Ω,bΩ,hΩ,hΩin,_⟩:=actual_qc_analytic_disk_extension hr' one_pos hρ
    (hm.mono (ball_subset_ball hr'r.le)) (hmi.mono (ball_subset_ball hr'r.le)) hmM
  obtain ⟨Λ,bΛ,hΛ,hΛin,_⟩:=actual_qc_analytic_disk_extension hr' one_pos hρ
    (hq.mono (ball_subset_ball hr'r.le)) (hqi.mono (ball_subset_ball hr'r.le)) hqM
  let E:=hΩ.1.1.homeomorph Ω
  obtain ⟨bI,hI⟩:=hΩ.inverse_isQCAnalytic
  obtain ⟨bG,hG⟩:=qc_comp hΛ hI
  let G:ℂ→ℂ:=Λ∘E.symm
  let W:=U∩D.ψ⁻¹' ball (0:ℂ) s
  have hW:IsOpen W:=D.ψd.continuousOn.isOpen_inter_preimage hU isOpen_ball
  refine ⟨G,bG,hG,W,hW,fun z hz=>⟨hSub hz,mem_ball_zero_iff.2 (hSmall z hz)⟩,inter_subset_left,?_⟩
  intro z hz
  let w:=D.ψ z/(s:ℂ)
  have hw:‖w‖<1:=by
    dsimp [w]
    rw [norm_div,norm_real,Real.norm_of_nonneg hs.le,div_lt_one hs]
    exact mem_ball_zero_iff.1 hz.2
  have hmz:m w=z:=by
    dsimp [m,w]
    rw [mul_comm (s:ℂ),div_mul_cancel₀ _ hsC,D.left z hz.1]
  have hEz:E w=z:=by change Ω w=z;rw [hΩin w hw.le,ofReal_one,div_one,hmz]
  change Λ (E.symm z)=g z
  rw [←hEz,E.symm_apply_apply,hΛin w hw.le,ofReal_one,div_one,hEz]
  change g (m w)=g z
  rw [hmz]

/-- Any positive phase tail of the actual tracked return is a
biholomorphic chart from its actual open phase domain onto the
outer return domain, and carries its full filled phase onto K. -/
theorem actual_little_phase_tail_chart {d n:ℕ}(hd:2≤d)(hn:0<n)
    {c:ℂ}(T:TrackedReturn d hd c n){i:ℕ}(hi:0 < i)(hin:i≤n):
    let f:=criticalIter d c
    let W:=f^[i] '' T.L.U
    IsOpen W∧IsPreconnected W∧Bornology.IsBounded W∧IsPreconnected Wᶜ∧
      BijOn (f^[n-i]) W T.L.V∧
      (f^[n-i]) '' (f^[i] '' littleFill T.L)=littleFill T.L:=by
  let f:=criticalIter d c
  let W:=f^[i] '' T.L.U
  have h0V:f^[n] 0∈T.L.V:=T.L.maps (littleFill_subset_U T.L T.h0)
  have hWphase:W=connectedComponentIn (f^[n-i]⁻¹' T.L.V) (f^[i] 0):=by
    change f^[i] '' T.L.U=_
    rw [T.hU]
    exact phase_image_component hd c hin T.L.Vopen T.hVb h0V
  have hiV:f^[n-i] (f^[i] 0)∈T.L.V:=by rw [←iterate_add_apply,Nat.sub_add_cancel hin];exact h0V
  have hWo:IsOpen W:=iterate_isOpenMap hd c i _ T.L.Uopen
  have hWc:IsPreconnected W:=by
    rw [hWphase];exact isPreconnected_connectedComponentIn
  have hWb:Bornology.IsBounded W:=by
    rw [hWphase];exact (iterate_preimage_bounded hd c (n-i) T.hVb).subset (connectedComponentIn_subset _ _)
  have hWf:IsPreconnected Wᶜ:=by rw [hWphase];exact actual_return_source_full hd T.L.Vopen T.hVb T.hVf
  have hTail:InjOn (f^[n-i]) W:=by
    rw [hWphase]
    apply actual_full_noncritical_iterate_inj hd c T.L.Vopen T.hVb T.hVf hiV
    intro z hz j hj
    rw [←hWphase] at hz
    obtain ⟨v,hv,rfl⟩:=hz
    rw [←iterate_add_apply]
    exact T.hSkip v hv (j+i) (by omega) (by omega)
  have hF:f^[n] '' T.L.U=T.L.V:=by
    rw [T.hU]
    have he:=phase_image_component (n:=n) (i:=n) hd c le_rfl T.L.Vopen T.hVb h0V
    rw [Nat.sub_self,iterate_zero,preimage_id] at he
    rw [he]
    exact subset_antisymm (connectedComponentIn_subset _ _)
      (T.hVc.subset_connectedComponentIn h0V subset_rfl)
  have hImage:(f^[n-i]) '' W=T.L.V:=by
    dsimp [W]
    rw [image_image]
    have he:(f^[n-i])∘(f^[i])=f^[n]:=by
      funext z
      simp only [Function.comp_apply,←iterate_add_apply,Nat.sub_add_cancel hin]
    change ((f^[n-i])∘(f^[i])) '' T.L.U=T.L.V
    rw [he,hF]
  have hKImage:(f^[n-i]) '' (f^[i] '' littleFill T.L)=littleFill T.L:=by
    rw [image_image]
    have he:(f^[n-i])∘(f^[i])=f^[n]:=by
      funext z
      simp only [Function.comp_apply,←iterate_add_apply,Nat.sub_add_cancel hin]
    change ((f^[n-i])∘(f^[i])) '' littleFill T.L=littleFill T.L
    rw [he]
    exact actual_return_image_little_fill hd T.L T.hU T.hVc T.hVb T.h0
  change IsOpen W∧IsPreconnected W∧Bornology.IsBounded W∧IsPreconnected Wᶜ∧
      BijOn (f^[n-i]) W T.L.V∧_
  exact ⟨hWo,hWc,hWb,hWf,⟨image_subset_iff.1 (hImage.le),hTail,hImage.ge⟩,hKImage⟩

/-- Globalize the true tail chart on the entire compact phase. -/
theorem actual_global_little_phase_tail {d n:ℕ}(hd:2≤d)(hn:0<n)
    {c:ℂ}(T:TrackedReturn d hd c n){i:ℕ}(hi:0 < i)(hin:i≤n):
    ∃G:ℂ→ℂ,∃b:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic G b∧
      G '' ((criticalIter d c)^[i] '' littleFill T.L)=littleFill T.L∧
      ∃W:Set ℂ,IsOpen W∧((criticalIter d c)^[i] '' littleFill T.L)⊆W∧
        EqOn G ((criticalIter d c)^[n-i]) W:=by
  let f:=criticalIter d c
  let W:=f^[i] '' T.L.U
  let K:=f^[i] '' littleFill T.L
  obtain ⟨hWo,hWc,hWb,hWf,hTail,hImg⟩:=actual_little_phase_tail_chart hd hn T hi hin
  have hK:IsCompact K:=(littleFill_isCompact T.L).image (return_continuous d c i)
  have hKn:K.Nonempty:=⟨f^[i] 0,mem_image_of_mem _ T.h0⟩
  have hKW:K⊆W:=image_mono (littleFill_subset_U T.L)
  have hUs:IsSimplyConnected W:=actual_full_target_simplyConnected hWo hWc hWb hWf
    (hKn.mono hKW)
  obtain ⟨G,b,hG,V,hVo,hKV,hVW,hEq⟩:=actual_globalize_compact_univalent hWo hUs hWb hK hKn hKW
    (LittleCycleDynamics.iterate_holo d c (n-i)).differentiableOn hTail.injOn
  refine ⟨G,b,hG,?_,V,hVo,hKV,hEq⟩
  change G '' K=littleFill T.L
  exact ((hEq.mono hKV).image_eq).trans hImg

/-- All finite phase comparisons are coherent with the original map
on the critical phase. They transport every exact critical orbit point
using one global QC germ per phase; common-contact compatibility is a
separate topological step. -/
theorem actual_finite_little_phase_comparison {d n:ℕ}(hd:2≤d)(hn:0<n)
    {a b:ℂ}(Ta:TrackedReturn d hd a n)(Tb:TrackedReturn d hd b n)
    {H:ℂ→ℂ}{bH:NoWanderingDomains.BeltramiCoeff}
    (hH:NoWanderingDomains.IsQCAnalytic H bH)
    (hImg:H '' littleFill Ta.L=littleFill Tb.L)
    (hConj:∀z∈littleFill Ta.L,(criticalIter d b)^[n] (H z)=H ((criticalIter d a)^[n] z))
    {i:ℕ}(hin:i < n):
    ∃J:ℂ→ℂ,∃bJ:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic J bJ∧
      J '' ((criticalIter d a)^[i] '' littleFill Ta.L)=
        (criticalIter d b)^[i] '' littleFill Tb.L∧
      (∀z∈littleFill Ta.L,J ((criticalIter d a)^[i] z)=(criticalIter d b)^[i] (H z)):=by
  by_cases hi:i=0
  · subst i
    refine ⟨H,bH,hH,?_,?_⟩
    · simpa using hImg
    · simp
  have hip:0 < i:=Nat.pos_of_ne_zero hi
  obtain ⟨A,bA,hA,hAImg,Wa,hWao,hKa,hAeq⟩:=actual_global_little_phase_tail hd hn Ta hip hin.le
  obtain ⟨B,bB,hB,hBImg,Wb,hWbo,hKb,hBeq⟩:=actual_global_little_phase_tail hd hn Tb hip hin.le
  let EB:=hB.1.1.homeomorph B
  obtain ⟨bI,hI,_⟩:=actual_qc_inversion_K hB
  obtain ⟨bHA,hHA⟩:=qc_comp hH hA
  obtain ⟨bJ,hJ⟩:=qc_comp hI hHA
  let J:ℂ→ℂ:=EB.symm∘H∘A
  have hJeq(z:ℂ):B (J z)=H (A z):=EB.apply_symm_apply _
  have hTransfer(z:ℂ)(hz:z∈littleFill Ta.L):
      J ((criticalIter d a)^[i] z)=(criticalIter d b)^[i] (H z):=by
    apply hB.1.1.injective
    have hzA:((criticalIter d a)^[i] z)∈Wa:=hKa (mem_image_of_mem _ hz)
    have hHz:H z∈littleFill Tb.L:=hImg ▸ mem_image_of_mem H hz
    have hzB:((criticalIter d b)^[i] (H z))∈Wb:=hKb (mem_image_of_mem _ hHz)
    rw [hJeq,hAeq hzA,hBeq hzB,←iterate_add_apply,Nat.sub_add_cancel hin.le,
      ←iterate_add_apply,Nat.sub_add_cancel hin.le]
    exact (hConj z hz).symm
  refine ⟨J,bJ,hJ,?_,hTransfer⟩
  ext y
  constructor
  · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
    rw [hTransfer z hz]
    exact mem_image_of_mem _ (hImg ▸ mem_image_of_mem H hz)
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨u,hu,rfl⟩:z∈H '' littleFill Ta.L:=hImg.symm ▸ hz
    exact ⟨_,mem_image_of_mem _ hu,hTransfer u hu⟩

end GeneralMultibrot.ActualAKLSFinitePhaseComparisons
