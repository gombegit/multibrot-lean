/- RECONSTRUCTED unverified. Literal source attached arc transported
to the genuine actual marked center exterior before compactification.
All true end labels and broad cutoff locations are retained. -/
module
public import GeneralMultibrot.ActualPrimitiveAttachedDisjointFamily
public import GeneralMultibrot.ActualPrimitiveMarkedCollapse
@[expose] public section
noncomputable section
open Set Topology Filter Metric Function
open GeneralMultibrot.ActualPrimitiveAttachedClassRecovery
open GeneralMultibrot.ActualPrimitiveSemiClosedCollar
open GeneralMultibrot.ActualPrimitiveMarkedCollapse
namespace GeneralMultibrot.ActualPrimitiveMappedRawSeedRecovery
set_option Elab.async false
set_option maxHeartbeats 2300000
local notation "I₀"=>unitInterval
def disk {κ:Type*}(E:κ→(ℂ≃ₜℂ))(j:κ):Set ℂ:=E j ''closedBall 0 1
def centerExterior {κ:Type*}(E:κ→(ℂ≃ₜℂ)):Set ℂ:=(⋃j,disk E j)ᶜ

variable {ι κ:Type*}(W G:ι→Set ℂ)(A:∀i,Collar (W i) (G i))
variable (hWo:∀i,IsOpen (W i))(hD:Pairwise (Disjoint on fun i=>closure (W i)))
variable (hG:∀i,G i⊆W i)
variable {i j:ι}(γ:C(I₀,ℂ))
variable (h0:γ 0∈frontier (W i))(h1:γ 1∈frontier (W j))
variable (hMid:∀u:I₀,u≠0→u≠1→∀k:ι,γ u∉closure (W k))
variable (hInj:Injective γ)
variable (E:κ→(ℂ≃ₜℂ))(r:κ→ℝ)
variable (M:↥((coreUnion G)ᶜ)≃ₜ(centerExterior E))
variable (k:ℂ→ℂ)(hM:∀z:↥((coreUnion G)ᶜ),(M z:ℂ)=k z)
variable (idx:ι≃κ)
variable (hEnd:∀i,EndTo (G i) (disk E (idx i)) k)
variable (hBuf:∀i,∀z∈closure (W i)\G i,k z∈E (idx i) ''closedBall 0 (r (idx i)))

structure MappedSeed where
  attached:Attached W G i j γ
  path:J→centerExterior E
  exact_path:∀t,path t=M (attached.path t)
  cont:Continuous path
  injective:Injective path
  proper:IsProperMap path
  middle_eq:∀u:I₀,(path (middleAt u):ℂ)=k (γ u)
  start_buf:∀t:J,(t:ℝ)≤1/3→(path t:ℂ)∈E (idx i) ''closedBall 0 (r (idx i))
  finish_buf:∀t:J,2/3≤(t:ℝ)→(path t:ℂ)∈E (idx j) ''closedBall 0 (r (idx j))
  start_low:∀O:Set ℂ,IsOpen O→disk E (idx i)⊆O→∃ε>0,∀t:J,(t:ℝ)<ε→(path t:ℂ)∈O
  finish_low:∀O:Set ℂ,IsOpen O→disk E (idx j)⊆O→∃ε>0,∀t:J,1-ε<(t:ℝ)→(path t:ℂ)∈O

include hM hEnd hBuf in
theorem actual_mapped_seed_of_attached(S:Attached W G i j γ):
    ∃Q:MappedSeed W G (i:=i) (j:=j) γ E r M k idx,Q.attached=S:=by
  let β:=M∘S.path
  have hβ:∀t:J,(β t:ℂ)=k (S.path t):=fun t=>hM (S.path t)
  refine ⟨⟨S,β,fun _=>rfl,M.continuous.comp S.continuous,
    M.injective.comp S.injective,M.isProperMap.comp S.proper,?_,?_,?_,?_,?_⟩,rfl⟩
  · intro u
    rw [hβ,S.raw_eq]
  · intro t ht
    rw [hβ]
    exact hBuf i _ (S.start_in t ht)
  · intro t ht
    rw [hβ]
    exact hBuf j _ (S.finish_in t ht)
  · intro O hO hDO
    obtain ⟨V,hV,hGV,hMap⟩:=hEnd i O hO hDO
    obtain ⟨ε,hε,hL⟩:=S.start_low V hV hGV
    refine ⟨ε,hε,fun t ht=>?_⟩
    rw [hβ]
    exact hMap ⟨hL t ht,fun h=> (S.path t).property (mem_iUnion.2 ⟨i,h⟩)⟩
  · intro O hO hDO
    obtain ⟨V,hV,hGV,hMap⟩:=hEnd j O hO hDO
    obtain ⟨ε,hε,hL⟩:=S.finish_low V hV hGV
    refine ⟨ε,hε,fun t ht=>?_⟩
    rw [hβ]
    exact hMap ⟨hL t ht,fun h=> (S.path t).property (mem_iUnion.2 ⟨j,h⟩)⟩
include A hWo hD hG h0 h1 hMid hInj hM hEnd hBuf in
theorem actual_mapped_raw_seed:Nonempty (MappedSeed W G (i:=i) (j:=j) γ E r M k idx):=by
  obtain ⟨S⟩:=actual_attached_source_block W G A γ hWo hD hG h0 h1 hMid hInj
  obtain ⟨Q,_⟩:=actual_mapped_seed_of_attached W G γ E r M k hM idx hEnd hBuf S
  exact ⟨Q⟩

open GeneralMultibrot.ActualPrimitiveAttachedDisjointFamily in
section
variable {σ:Type*}(g:σ→C(I₀,ℂ))(lf rf:σ→ι)
variable (h0f:∀u,g u 0∈frontier (W (lf u)))(h1f:∀u,g u 1∈frontier (W (rf u)))
variable (hMf:∀u t,t≠0→t≠1→∀q,g u t∉closure (W q))
variable (hIf:∀u,Injective (g u))(hDf:Pairwise (Disjoint on fun u=>range (g u)))
include A hWo hD hG h0f h1f hMf hIf hDf hM hEnd hBuf in
theorem actual_mapped_finite_seeds:
    ∃Q:∀u,MappedSeed W G (i:=lf u) (j:=rf u) (g u) E r M k idx,
      Pairwise (Disjoint on fun u=>range (Q u).path):=by
  obtain ⟨S,hS⟩:=actual_attached_family W G A hWo hD g lf rf h0f h1f hMf hIf hDf hG
  choose Q hQ using fun u=>actual_mapped_seed_of_attached W G (g u) E r M k hM idx hEnd hBuf (S u)
  refine ⟨Q,?_⟩
  intro u v huv
  apply disjoint_left.2
  intro z hz hz'
  obtain ⟨t,ht⟩:=hz
  obtain ⟨t',ht'⟩:=hz'
  rw [(Q u).exact_path t,hQ u] at ht
  rw [(Q v).exact_path t',hQ v] at ht'
  have he:M ((S u).path t)=M ((S v).path t'):=ht.trans ht'.symm
  exact disjoint_left.1 (hS huv) ⟨t,rfl⟩ ⟨t',(M.injective he).symm⟩
end
end GeneralMultibrot.ActualPrimitiveMappedRawSeedRecovery
#print axioms GeneralMultibrot.ActualPrimitiveMappedRawSeedRecovery.actual_mapped_raw_seed
#print axioms GeneralMultibrot.ActualPrimitiveMappedRawSeedRecovery.actual_mapped_finite_seeds
