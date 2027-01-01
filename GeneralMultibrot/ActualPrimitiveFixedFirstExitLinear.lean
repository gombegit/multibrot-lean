/- Actual fixed inverse-tower coefficient transport is a bounded
complex-linear operator, not merely a separately chosen measurable
coefficient for each parameter. Never-exiting orbits have coefficient
zero exactly; outside the fixed trap and seed there is zero support.
No variable inverse tower is used. SOURCE ONLY. -/
module
public import GeneralMultibrot.FirstExitBeltrami
public import GeneralMultibrot.ActualMRMTL2Operators
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex MeasureTheory
open scoped ENNReal NNReal ComplexConjugate
open GeneralMultibrot.FirstExitBeltrami
open GeneralMultibrot.ActualMRMTL2Operators
namespace GeneralMultibrot.ActualPrimitiveFixedFirstExitLinear
set_option autoImplicit false
set_option maxHeartbeats 5000000

/-- Exact pointwise fixed-tower equations, including the infinite
orbit zero convention. -/
structure Tower (Q:ℂ→ℂ)(A:Set ℂ)(α b μ:ℂ→ℂ):Prop where
  out:∀z∉A,μ z=b z
  inn:∀z∈A,μ z=α z*μ (Q z)
  stay:∀z,(∀n,Q^[n] z∈A)→μ z=0

theorem tower_unique {Q:ℂ→ℂ}{A:Set ℂ}{α b μ ν:ℂ→ℂ}
    (hμ:Tower Q A α b μ)(hν:Tower Q A α b ν):μ=ν:=by
  funext z
  by_cases hs:∀n,Q^[n] z∈A
  · rw[hμ.stay z hs,hν.stay z hs]
  · push_neg at hs
    obtain ⟨n,hn⟩:=hs
    have hExit:∀n z,Q^[n] z∉A→μ z=ν z:=by
      intro n
      induction n with
      | zero=>intro w hw;rw[hμ.out w hw,hν.out w hw]
      | succ n ih=>
        intro w hw
        by_cases hW:w∈A
        · rw[hμ.inn w hW,hν.inn w hW,ih (Q w) (by rwa[←iterate_succ_apply])]
        · rw[hμ.out w hW,hν.out w hW]
    exact hExit n z hn

theorem tower_add {Q:ℂ→ℂ}{A:Set ℂ}{α b₁ b₂ μ₁ μ₂:ℂ→ℂ}
    (h₁:Tower Q A α b₁ μ₁)(h₂:Tower Q A α b₂ μ₂):
    Tower Q A α (b₁+b₂) (μ₁+μ₂):=by
  constructor
  · intro z hz;simp[h₁.out z hz,h₂.out z hz]
  · intro z hz;simp[h₁.inn z hz,h₂.inn z hz,mul_add]
  · intro z hz;simp[h₁.stay z hz,h₂.stay z hz]

theorem tower_smul {Q:ℂ→ℂ}{A:Set ℂ}{α b μ:ℂ→ℂ}
    (h:Tower Q A α b μ)(c:ℂ):
    Tower Q A α (c•b) (c•μ):=by
  constructor
  · intro z hz;simp[h.out z hz]
  · intro z hz;simp[h.inn z hz,smul_eq_mul,mul_left_comm]
  · intro z hz;simp[h.stay z hz]

variable {K:Set ℂ}(hK:IsCompact K)
def seedExt (g:C(K,ℂ)):ℂ→ℂ:=Function.extend Subtype.val g (fun _=>0)

theorem seedExt_mem (g:C(K,ℂ))(z:K):seedExt g z=g z:=
  Subtype.val_injective.extend_apply g _ z

theorem seedExt_out (g:C(K,ℂ)){z:ℂ}(hz:z∉K):seedExt g z=0:=by
  exact Function.extend_apply' g _ z (by rintro ⟨w,rfl⟩;exact hz w.2)

include hK in
theorem seedExt_measurable (g:C(K,ℂ)):Measurable (seedExt g):=
  (MeasurableEmbedding.subtype_coe hK.isClosed.measurableSet).measurable_extend
    g.continuous.measurable measurable_const

theorem seedExt_add (g h:C(K,ℂ)):seedExt (g+h)=seedExt g+seedExt h:=by
  funext z
  by_cases hz:z∈K
  · change seedExt (g+h) (⟨z,hz⟩:K)=seedExt g (⟨z,hz⟩:K)+seedExt h (⟨z,hz⟩:K)
    rw[seedExt_mem,seedExt_mem,seedExt_mem];rfl
  · simp[seedExt_out _ hz]

theorem seedExt_smul (c:ℂ)(g:C(K,ℂ)):seedExt (c•g)=c•seedExt g:=by
  funext z
  by_cases hz:z∈K
  · change seedExt (c•g) (⟨z,hz⟩:K)=c•seedExt g (⟨z,hz⟩:K)
    rw[seedExt_mem,seedExt_mem];rfl
  · simp[seedExt_out _ hz]

/-- The exact first exit transport operator and pointwise representatives
with measurable bounded coefficient, literal recurrence and compact support
whenever the fixed trap and fixed seed lie in a common compact set. -/
theorem actual_fixed_first_exit_transport
    {Q:ℂ→ℂ}{A L:Set ℂ}{α:ℂ→ℂ}
    (hQ:Measurable Q)(hA:MeasurableSet A)(hα:Measurable α)
    (hαB:∀z,‖α z‖≤1)(hAL:A⊆L)(hKL:K⊆L):
    letI:CompactSpace K:=isCompact_iff_compactSpace.1 hK
    ∃T:C(K,ℂ)→L[ℂ]Linf,∃M:C(K,ℂ)→ℂ→ℂ,
      ∀g,Measurable (M g) ∧
        (∀z,‖M g z‖≤‖g‖) ∧
        Tower Q A α (seedExt g) (M g) ∧
        (∀z∉L,M g z=0) ∧ (T g:ℂ→ℂ)=ᵐ[volume] M g:=by
  letI:CompactSpace K:=isCompact_iff_compactSpace.1 hK
  have hSeed(g:C(K,ℂ))(z:ℂ):‖seedExt g z‖≤‖g‖:=by
    by_cases hz:z∈K
    · exact (seedExt_mem g ⟨z,hz⟩).symm ▸ g.norm_coe_le_norm ⟨z,hz⟩
    · rw[seedExt_out _ hz,norm_zero];exact norm_nonneg _
  have hM(g:C(K,ℂ)):=exists_firstExit_coefficient hQ hA hα
    (seedExt_measurable hK g) (norm_nonneg g) hαB (hSeed g)
  choose M hMm hMb hMout hMin hMstay using hM
  have hTw(g:C(K,ℂ)):Tower Q A α (seedExt g) (M g):=
    ⟨hMout g,hMin g,hMstay g⟩
  have hOut(g:C(K,ℂ))(z:ℂ)(hz:z∉L):M g z=0:=by
    rw[hMout g z (fun ha=>hz (hAL ha)),seedExt_out _ (fun hk=>hz (hKL hk))]
  have hAdd(g h:C(K,ℂ)):M (g+h)=M g+M h:=
    tower_unique (hTw (g+h)) ((seedExt_add g h).symm ▸ tower_add (hTw g) (hTw h))
  have hSmul(c:ℂ)(g:C(K,ℂ)):M (c•g)=c•M g:=
    tower_unique (hTw (c•g)) ((seedExt_smul c g).symm ▸ tower_smul (hTw g) c)
  have hMem(g:C(K,ℂ)):MemLp (M g) ⊤ volume:=
    memLp_top_of_bound (hMm g).aestronglyMeasurable ‖g‖
      (.of_forall (hMb g))
  let T₀(g:C(K,ℂ)):Linf:=(hMem g).toLp (M g)
  have hT₀(g:C(K,ℂ)):(T₀ g:ℂ→ℂ)=ᵐ[volume] M g:=MemLp.coeFn_toLp _
  let J:C(K,ℂ)→ₗ[ℂ]Linf:=
    {toFun:=T₀
     map_add':=by
      intro g h;apply Lp.ext
      filter_upwards[hT₀ (g+h),hT₀ g,hT₀ h,Lp.coeFn_add (T₀ g) (T₀ h)] with z h1 h2 h3 h4
      simp only[Pi.add_apply] at h4
      change T₀ (g+h) z=(T₀ g+T₀ h) z
      rw[h4,h1,h2,h3,hAdd];rfl
     map_smul':=by
      intro c g;apply Lp.ext
      filter_upwards[hT₀ (c•g),hT₀ g,Lp.coeFn_smul c (T₀ g)] with z h1 h2 h3
      change T₀ (c•g) z=(c•T₀ g) z
      rw[h1,h3,hSmul];simp only[Pi.smul_apply,h2] }
  have hBound(g:C(K,ℂ)):‖J g‖≤1*‖g‖:=by
    rw[one_mul];change ‖T₀ g‖≤‖g‖
    rw[Lp.norm_def,eLpNorm_congr_ae (hT₀ g)]
    have he:eLpNorm (M g) ⊤ volume≤ENNReal.ofReal ‖g‖:=by
      rw[eLpNorm_exponent_top (hMm g).aestronglyMeasurable]
      apply essSup_le_of_ae_le (hfbdd:=Filter.isCobounded_le_of_bot)
      filter_upwards[] with z
      rw[←ofReal_norm];exact ENNReal.ofReal_le_ofReal (hMb g z)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq
      (ENNReal.toReal_ofReal (norm_nonneg _))
  let T:C(K,ℂ)→L[ℂ]Linf:=J.mkContinuous 1 hBound
  exact ⟨T,M,fun g=>⟨hMm g,hMb g,hTw g,hOut g,hT₀ g⟩⟩

/-- Actual parameter-holomorphic output of the fixed tower. The
representative is supported in L before MRMT is applied, while
the operator is complex-linear in the seed Banach space. -/
theorem actual_holomorphic_fixed_first_exit
    {E:Type*}[NormedAddCommGroup E][NormedSpace ℂ E]
    {Q:ℂ→ℂ}{A L:Set ℂ}{α:ℂ→ℂ}
    (hQ:Measurable Q)(hA:MeasurableSet A)(hα:Measurable α)
    (hαB:∀z,‖α z‖≤1)(hAL:A⊆L)(hKL:K⊆L)
    {P:Set E}:
    letI:CompactSpace K:=isCompact_iff_compactSpace.1 hK
    ∀ {μ:E→C(K,ℂ)},DifferentiableOn ℂ μ P→
    ∃F:E→Linf,∃β:E→ℂ→ℂ,DifferentiableOn ℂ F P∧
      ∀p∈P,Measurable (β p)∧ (∀z,‖β p z‖≤‖μ p‖) ∧
       Tower Q A α (seedExt (μ p)) (β p)∧
       (∀z∉L,β p z=0)∧ (F p:ℂ→ℂ)=ᵐ[volume] β p:=by
  letI:CompactSpace K:=isCompact_iff_compactSpace.1 hK
  intro μ hμ
  obtain ⟨T,M,hT⟩:=actual_fixed_first_exit_transport hK hQ hA hα hαB hAL hKL
  exact ⟨fun p=>T (μ p),fun p=>M (μ p),T.differentiable.comp_differentiableOn hμ,
    fun p hp=>hT (μ p)⟩

end GeneralMultibrot.ActualPrimitiveFixedFirstExitLinear
