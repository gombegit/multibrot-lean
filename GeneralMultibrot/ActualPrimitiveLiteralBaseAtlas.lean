/- Retain the measured system's literal AF maps under a bijective
relabeling of the actual finite original core partition. No new
annular chart at level zero. SOURCE-ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveOriginalAtlasFamily
public import GeneralMultibrot.ActualPrimitivePartTowerExistence
public import GeneralMultibrot.ActualALMarkedSystemReindex
public import GeneralMultibrot.CanonicalMeasuredFamily
@[expose] public section
noncomputable section
open Set Function Filter Topology Complex
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap
open GeneralMultibrot.ActualPrimitivePartTowerExistence
open GeneralMultibrot.ActualPrimitiveOriginalAtlasFamily
open GeneralMultibrot.ActualPrimitiveOriginalLowPreselection
open GeneralMultibrot.ActualALMeasuredSelection
namespace GeneralMultibrot.ActualPrimitiveLiteralBaseAtlas
set_option maxHeartbeats 4500000

/-- The numbering of two true partitions of the same compact set
is related by a bijection, with literally identical compact parts. -/
theorem actual_part_relabel {K:Set ℂ}(P Q:Parts K):
    ∃e:Fin P.n≃Fin Q.n,∀i,P.E i=Q.E (e i):=by
  classical
  have hMatch(i:Fin P.n):∃j:Fin Q.n,P.E i=Q.E j:=by
    obtain ⟨x,hx⟩:=P.nonempty i
    have hxK:=P.sub i hx
    rw[Q.actual_whole_union] at hxK
    obtain ⟨j,hj⟩:=mem_iUnion.1 hxK
    exact ⟨j,(actual_subset_part Q (P.connected i) (P.sub i) j hx hj).antisymm
      (actual_subset_part P (Q.connected j) (Q.sub j) i hj hx)⟩
  choose e he using hMatch
  have hi:Injective e:=by
    intro i j hij
    by_contra hn
    obtain ⟨x,hx⟩:=P.nonempty i
    have hEq:P.E i=P.E j:=(he i).trans ((congrArg Q.E hij).trans (he j).symm)
    exact disjoint_left.1 (P.disj hn) hx (hEq ▸ hx)
  have hs:Surjective e:=by
    intro j
    obtain ⟨x,hx⟩:=Q.nonempty j
    have hxK:=Q.sub j hx
    rw[P.actual_whole_union] at hxK
    obtain ⟨i,hi⟩:=mem_iUnion.1 hxK
    refine ⟨i,?_⟩
    by_contra hn
    exact disjoint_left.1 (Q.disj hn) ((he i) ▸ hi) hx
  exact ⟨Equiv.ofBijective e ⟨hi,hs⟩,he⟩

variable {G:ℂ→ℂ}{Ktot:Set ℂ}(Q:PartTower G Ktot)
variable {p:ℕ}{V:Set ℂ}{K:Fin p→Set ℂ}
variable (e:Fin (Q.P 0).n≃Fin p)(hK:∀i,(Q.P 0).E i=K (e i))
variable (C:PhysicalHoles V K)
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
variable (H:Sys (physicalDomain V K) (physicalF V K) P h)
variable (Ex:EndExhaustion (U:=V) (K:=K) P h)
variable {φ θ:Fin p→ℂ→ℂ}(hExt:∀i,ExteriorPair (K i) (φ i) (θ i))
variable (hUE:∀i,UniversalEnd (physicalDomain V K) (𝓝ˢ (K i)) (θ i) (P (some i)) (h (some i)))

include hK in
theorem baseDomain_eq:physicalDomain V (Q.P 0).E=physicalDomain V K:=by
  rw[show (Q.P 0).E=fun i=>K (e i) from funext hK]
  exact actual_AL_hole_domain_reindex e
include hK in
theorem baseFilter_eq(i:Option (Fin (Q.P 0).n)):
    physicalF V (Q.P 0).E i=physicalF V K (Equiv.optionCongr e i):=by
  cases i with
  | none=>rfl
  | some i=>change 𝓝ˢ ((Q.P 0).E i)=𝓝ˢ (K (e i));rw[hK]

def baseHoles:PhysicalHoles V (Q.P 0).E:=by
  have hcard:(Q.P 0).n=p:=by simpa using Fintype.card_congr e
  refine ⟨hcard.symm ▸ C.two,C.openU,?_,?_,?_⟩
  · intro i;rw[hK];exact C.compact _
  · intro i;rw[hK];exact C.sub _
  · intro i j hn;rw[hK,hK];exact C.disj _ _ (fun he=>hn (e.injective he))

def baseSys:Sys (physicalDomain V (Q.P 0).E) (physicalF V (Q.P 0).E)
    (fun i=>P (Equiv.optionCongr e i)) (fun i=>h (Equiv.optionCongr e i)):=by
  let E:=Equiv.optionCongr e
  refine ⟨fun i=>?_,fun i j hn=>?_,fun i j=>?_⟩
  · rw[baseDomain_eq Q e hK,baseFilter_eq Q e hK];exact H.af (E i)
  · rw[baseFilter_eq Q e hK,baseFilter_eq Q e hK];exact H.disj _ _ (fun he=>hn (E.injective he))
  · obtain ⟨k,hk₀,hk₁⟩:=H.third (E i) (E j)
    exact ⟨E.symm k,fun he=>hk₀ (by rw[←he,E.apply_symm_apply]),fun he=>hk₁ (by rw[←he,E.apply_symm_apply])⟩

def baseExhaust:EndExhaustion (U:=V) (K:=(Q.P 0).E)
    (fun i=>P (Equiv.optionCongr e i)) (fun i=>h (Equiv.optionCongr e i)):=by
  refine ⟨?_,?_⟩
  · intro t ht;rw[baseDomain_eq Q e hK];exact Ex.outer t ht
  · intro i t ht;rw[baseDomain_eq Q e hK,hK];exact Ex.inner (e i) t ht

/-- Original measured AF system, exhaustion, and exterior coordinates
with the exact finite core relabeling. The lower neighborhoods are
chosen by actual_original_low_plan on that very AF system. -/
def baseAtlas:Atlas Q 0 V:=by
  let H' := baseSys Q e hK H
  let Ex' := baseExhaust Q e hK Ex
  let C' := baseHoles Q e hK C
  refine ⟨C', (fun i => P (Equiv.optionCongr e i)), (fun i => h (Equiv.optionCongr e i)),
    H', Ex', (fun i => φ (e i)), (fun i => θ (e i)), ?_, ?_,
    (actual_original_low_plan C' H' Ex').some⟩
  · intro i
    change ExteriorPair ((Q.P 0).E i) (φ (e i)) (θ (e i))
    rw [hK]
    exact hExt (e i)
  · intro i
    change UniversalEnd (physicalDomain V (Q.P 0).E) (𝓝ˢ ((Q.P 0).E i))
      (θ (e i)) (P (some (e i))) (h (some (e i)))
    rw [baseDomain_eq Q e hK,hK]
    exact hUE (e i)

theorem baseAtlas_charts:
    let A:=baseAtlas Q e hK C H Ex hExt hUE
    A.P=(fun i=>P (Equiv.optionCongr e i))∧A.h=(fun i=>h (Equiv.optionCongr e i)):=
  ⟨rfl,rfl⟩

/-- Reindex the Arc itself, not its physical arc or width. -/
def relabelArc {ι κ:Type*}(E:κ≃ι){P:ι→ℂ→ℂ}{h:ι→ℝ}(a:Arc P h):
    Arc (fun i=>P (E i)) (fun i=>h (E i)):=by
  refine ⟨E.symm a.e,E.symm a.f,a.T,a.T',?_,?_⟩
  · simpa only[E.apply_symm_apply] using a.L
  · simpa only[E.apply_symm_apply] using a.N

def relabelRec {ι κ:Type*}(E:κ≃ι){P:ι→ℂ→ℂ}{h:ι→ℝ}{a:Arc P h}(R:Rec a):
    Rec (relabelArc E a):=by
  refine ⟨R.lo,R.hi,R.W,R.Φ,R.Ψ,R.lt,?_,?_⟩
  · simpa only[Arc.J,relabelArc,E.apply_symm_apply] using R.J_eq
  · simpa only[relabelArc,E.apply_symm_apply] using R.q

/-- The measured rectangles are reindexed without rechoosing the
physical family or its rectangle maps. -/
def relabelMeasured {m:ℕ}{a:Fin m→Arc P h}(D:MeasuredCanonicalFamily H a):
    MeasuredCanonicalFamily (baseSys Q e hK H) (fun j=>relabelArc (Equiv.optionCongr e) (a j)):=by
  let E:=Equiv.optionCongr e
  refine ⟨(fun j => relabelRec E (D.R j)), D.X, D.q, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    change D.X j = max 0 ((D.R j).W - 2)
    exact D.width_eq j
  · intro j z
    change D.q j z = P (E (E.symm (a j).e)) ((D.R j).Φ (z+1))
    rw [E.apply_symm_apply]
    exact D.chart_eq j z
  · rw [baseDomain_eq Q e hK]
    exact D.rect
  · intro j x hx O hO
    apply D.start j x hx O
    rw [baseFilter_eq Q e hK] at hO
    change O ∈ physicalF V K (E (E.symm (a j).e)) at hO
    rwa [E.apply_symm_apply] at hO
  · intro j x hx O hO
    apply D.finish j x hx O
    rw [baseFilter_eq Q e hK] at hO
    change O ∈ physicalF V K (E (E.symm (a j).f)) at hO
    rwa [E.apply_symm_apply] at hO

theorem relabelMeasured_exact {m:ℕ}{a:Fin m→Arc P h}(D:MeasuredCanonicalFamily H a):
    (relabelMeasured Q e hK H D).X=D.X∧(relabelMeasured Q e hK H D).q=D.q:=⟨rfl,rfl⟩

end GeneralMultibrot.ActualPrimitiveLiteralBaseAtlas
#print axioms GeneralMultibrot.ActualPrimitiveLiteralBaseAtlas.actual_part_relabel
#print axioms GeneralMultibrot.ActualPrimitiveLiteralBaseAtlas.baseAtlas
#print axioms GeneralMultibrot.ActualPrimitiveLiteralBaseAtlas.relabelMeasured
