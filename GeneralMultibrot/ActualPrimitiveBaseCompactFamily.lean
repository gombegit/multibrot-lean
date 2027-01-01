/- Genuine simultaneous compact center representatives of a finite
embedded original forward marked-arc family. The same coherent base
marking sends each end to its actual marked center disk. The center
collar cut times and both low ends are derived, not assumptions. -/
module
public import GeneralMultibrot.ActualPrimitiveLiteralProjectField
public import GeneralMultibrot.ActualPrimitiveFiniteCompactRepresentatives
public import GeneralMultibrot.ActualPrimitiveRegisterRawProject
@[expose] public section
noncomputable section
open Set Function Topology Metric Filter
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.PrimitiveCanonicalProperClass
open GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap
open GeneralMultibrot.ActualPrimitiveOriginalAtlasFamily
open GeneralMultibrot.ActualPrimitiveLiteralProjectField
open GeneralMultibrot.ActualPrimitiveRegisterRawProject
open GeneralMultibrot.ActualPrimitiveProjectedCompactClass
open GeneralMultibrot.ActualPrimitiveMarkedCollapse
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
open GeneralMultibrot.ActualPrimitiveCompactSpliceRecovery (clos)
open GeneralMultibrot.ActualPrimitiveCompactKahnClass
open GeneralMultibrot.ActualPrimitiveFiniteCompactRepresentatives
open GeneralMultibrot.ActualPrimitiveDetouredTowerClass (phom_map_homeo)
open GeneralMultibrot.RouteArcCount GeneralMultibrot.PrimitiveKahnSource
namespace GeneralMultibrot.ActualPrimitiveBaseCompactFamily
set_option maxHeartbeats 4500000
variable {F G:ℂ→ℂ}{K L:Set ℂ}{P:PartTower F K}{Q:PartTower G L}
variable (M:MarkedParts F G K L P Q)(V:Set ℂ)(At:Atlas Q 0 V)
variable (E:Fin (P.P 0).n→ℂ≃ₜℂ)(hE:core F K 0=⋃i,disk E i)
variable (hDisk:∀i,disk E i=(P.P 0).E i)
variable (B:Fin (P.P 0).n→ℝ)(hB:∀i,1<B i)(hSep:Pairwise (Disjoint on broad E B))
variable {σ:Type}[Finite σ](a:σ→Arc At.P At.h)
variable (A:∀u,MarkedPath (Y:=physicalDomain V (Q.P 0).E) (a u))
variable (lf rf:σ→Fin (Q.P 0).n)(hL:∀u,(a u).e=some (lf u))(hR:∀u,(a u).f=some (rf u))
variable (hI:∀u,Injective (A u).path)(hD:Pairwise (Disjoint on fun u=>range (A u).path))
def β(u:σ):J→ext E:=(targetCoreHomeo E hE).symm∘(M.H 0).symm∘fullBaseIncl (Q:=Q) V∘(A u).path
theorem beta_value(u:σ)(t:J):(β M V At E hE a A u t:ℂ)=M.k 0 ((A u).path t):=
  (totalHomeo_apply (M.H 0).symm (z:=((A u).path t:ℂ)) (fullBaseIncl (Q:=Q) V ((A u).path t)).property).symm

theorem beta_cont(u:σ):Continuous (β M V At E hE a A u):=
  (targetCoreHomeo E hE).symm.continuous.comp ((M.H 0).symm.continuous.comp
    ((continuous_subtype_val.subtype_mk _).comp (path_cont At.H (A u))))
include hI in
theorem beta_inj(u:σ):Injective (β M V At E hE a A u):=
  (targetCoreHomeo E hE).symm.injective.comp ((M.H 0).symm.injective.comp
    ((show Injective (fullBaseIncl (Q:=Q) V) from fun x y he=>Subtype.ext (congrArg (fun z:lev G L 0=>(z:ℂ)) he)).comp (hI u)))
include hD in
theorem beta_disj:Pairwise (Disjoint on fun u=>range (β M V At E hE a A u)):=by
  intro u v huv
  apply disjoint_left.2
  rintro _ ⟨x,rfl⟩ ⟨y,he⟩
  have he':(A v).path y=(A u).path x:=by
    apply Subtype.ext
    exact congrArg (fun z:lev G L 0=>(z:ℂ)) ((M.H 0).symm.injective ((targetCoreHomeo E hE).symm.injective he))
  exact disjoint_left.1 (hD huv) (mem_range_self _) ⟨y,he'⟩
include hL hDisk in
theorem actual_base_beta_low(u:σ)(ε:ℝ)(hε:0<ε):∃δ>0,∀t:J,(t:ℝ)<δ→‖qL E (β M V At E hE a A u) ((M.e 0).symm (lf u)) t‖<1+ε:=by
  let i:Fin (P.P 0).n:=(M.e 0).symm (lf u)
  let O:=E i ''ball (0:ℂ) (1+ε)
  have hO:IsOpen O:=(E i).isOpenMap _ isOpen_ball
  have hSub:(P.P 0).E i⊆O:=by rw [←hDisk];exact image_mono (closedBall_subset_ball (by linarith))
  obtain ⟨U,hU,hKU,hMap⟩:=M.endB 0 (lf u) O hO hSub
  have hUfilter:U∈physicalF V (Q.P 0).E (a u).e:=by
    rw [hL];exact hU.mem_nhdsSet.2 hKU
  obtain ⟨r,hr,hUR⟩:=(At.H.af (a u).e).low U hUfilter
  obtain ⟨δ,hδ,hD⟩:=(A u).start r hr
  refine ⟨δ,hδ,?_⟩
  intro t ht
  have hMem:((A u).path t:ℂ)∈U:=by
    rw [←(A u).projects t]
    exact hUR _ ((A u).maps t) (hD t ht)
  have hN:((A u).path t:ℂ)∉(Q.P 0).E (lf u):=fun hn=>((A u).path t).property.2 (mem_iUnion.2 ⟨_,hn⟩)
  obtain ⟨z,hz,he⟩:=hMap ⟨hMem,hN⟩
  unfold qL
  rw [beta_value,show M.k 0 ((A u).path t)=E i z from he.symm,(E i).symm_apply_apply]
  exact mem_ball_zero_iff.1 hz
include hR hDisk in
theorem actual_base_beta_high(u:σ)(ε:ℝ)(hε:0<ε):∃δ>0,∀t:J,(t:ℝ)<δ→‖qR E (β M V At E hE a A u) ((M.e 0).symm (rf u)) t‖<1+ε:=by
  let i:Fin (P.P 0).n:=(M.e 0).symm (rf u)
  let O:=E i ''ball (0:ℂ) (1+ε)
  have hO:IsOpen O:=(E i).isOpenMap _ isOpen_ball
  have hSub:(P.P 0).E i⊆O:=by rw [←hDisk];exact image_mono (closedBall_subset_ball (by linarith))
  obtain ⟨U,hU,hKU,hMap⟩:=M.endB 0 (rf u) O hO hSub
  have hUf:U∈physicalF V (Q.P 0).E (a u).f:=by rw [hR];exact hU.mem_nhdsSet.2 hKU
  obtain ⟨r,hr,hUR⟩:=(At.H.af (a u).f).low U hUf
  obtain ⟨δ,hδ,hD⟩:=(A u).finish r hr
  refine ⟨δ,hδ,?_⟩
  intro t ht
  let s:=revJ t
  have hs:1-δ<(s:ℝ):=by change 1-δ<1-(t:ℝ);linarith
  have hMem:((A u).path s:ℂ)∈U:=by
    rw [←(A u).projects s,←(a u).L.c _ ((A u).maps s)]
    exact hUR _ ((a u).L.m ((A u).maps s)) (hD s hs)
  have hN:((A u).path s:ℂ)∉(Q.P 0).E (rf u):=fun hn=>((A u).path s).property.2 (mem_iUnion.2 ⟨_,hn⟩)
  obtain ⟨z,hz,he⟩:=hMap ⟨hMem,hN⟩
  unfold qR
  rw [beta_value,show M.k 0 ((A u).path s)=E i z from he.symm,(E i).symm_apply_apply]
  exact mem_ball_zero_iff.1 hz

structure CompactBaseFamily where
  compact:σ→C(I₀,ℂ)
  proper:∀u,Proper (⋃i,disk E i) (compact u)
  start:∀u,compact u 0∈disk E ((M.e 0).symm (lf u))
  finish:∀u,compact u 1∈disk E ((M.e 0).symm (rf u))
  inj:∀u,Injective (compact u)
  disjoint:Pairwise (Disjoint on fun u=>range (compact u))
  markedClass:∀u,PHom ((M.H 0).symm∘fullBaseIncl (Q:=Q) V∘(A u).path)
    (targetCoreHomeo E hE∘actualGap E (compact u) (proper u))
include hB hSep hL hR hDisk hI hD in
theorem actual_base_compact_family:
    Nonempty (CompactBaseFamily M V At E hE a A lf rf):=by
  let f:=β M V At E hE a A
  let li:=fun u=>(M.e 0).symm (lf u)
  let ri:=fun u=>(M.e 0).symm (rf u)
  have hA(u:σ):∃v:J,(v:ℝ)≤1/3∧∀t:J,(t:ℝ)≤v→(f u t:ℂ)∈broad E B (li u):=by
    let ε:ℝ:=(B (li u)-1)/2
    have he:0<ε:=half_pos (sub_pos.2 (hB _))
    obtain ⟨δ,hδ,hδB⟩:=actual_base_beta_low M V At E hE hDisk a A lf hL u ε he
    let v:J:=⟨min (δ/2) (1/3),lt_min (half_pos hδ) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
    refine ⟨v,min_le_right _ _,fun t ht=>?_⟩
    have hlt:(t:ℝ)<δ:=ht.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ))
    have hN:=hδB t hlt
    exact (mem_broad_iff E B (li u) _).2 (hN.le.trans (by dsimp [ε,li];linarith [hB ((M.e 0).symm (lf u))]))
  have hZ(u:σ):∃v:J,2/3≤(v:ℝ)∧∀t:J,(v:ℝ)≤t→(f u t:ℂ)∈broad E B (ri u):=by
    let ε:ℝ:=(B (ri u)-1)/2
    have he:0<ε:=half_pos (sub_pos.2 (hB _))
    obtain ⟨δ,hδ,hδB⟩:=actual_base_beta_high M V At E hE hDisk a A rf hR u ε he
    let v:J:=⟨1-min (δ/2) (1/3),by have:=min_le_right (δ/2) (1/3:ℝ);linarith,
      sub_lt_self _ (lt_min (half_pos hδ) (by norm_num))⟩
    refine ⟨v,by change 2/3≤1-min (δ/2) (1/3);linarith [min_le_right (δ/2) (1/3:ℝ)],fun t ht=>?_⟩
    have hlt:(revJ t:ℝ)<δ:=by change 1-(t:ℝ)<δ;change 1-min (δ/2) (1/3)≤(t:ℝ) at ht;linarith [min_le_left (δ/2) (1/3:ℝ)]
    have hN:=hδB (revJ t) hlt
    unfold qR at hN
    rw [revJ_revJ] at hN
    exact (mem_broad_iff E B (ri u) _).2 (hN.le.trans (by dsimp [ε,ri];linarith [hB ((M.e 0).symm (rf u))]))
  choose l hl hLeft using hA
  choose r hr hRight using hZ
  obtain ⟨Rep,hRep⟩:=actual_finite_compact_representatives E B hB hSep f li ri l r
    (fun u=>(hl u).trans (by linarith [hr u])) (beta_cont M V At E hE a A) (beta_inj M V At E hE a A hI)
    (beta_disj M V At E hE a A hD) hLeft hRight
    (actual_base_beta_low M V At E hE hDisk a A lf hL) (actual_base_beta_high M V At E hE hDisk a A rf hR)
  let proper(u:σ):Proper (⋃i,disk E i) (Rep u).compact:=⟨mem_iUnion.2 ⟨li u,(Rep u).start⟩,mem_iUnion.2 ⟨ri u,(Rep u).finish⟩,
    fun t h0 h1=>(Rep u).interior t h0 h1⟩
  refine ⟨⟨fun u=>(Rep u).compact,proper,fun u=>(Rep u).start,fun u=>(Rep u).finish,fun u=>(Rep u).injective,hRep,fun u=>?_⟩⟩
  have hPH:PHom (f u) (actualGap E (Rep u).compact (proper u)):=⟨(Rep u).H,(Rep u).proper,(Rep u).startHom,fun t=>Subtype.ext ((Rep u).finishHom t)⟩
  have hP:=phom_map_homeo (targetCoreHomeo E hE) hPH
  have he:targetCoreHomeo E hE∘f u=(M.H 0).symm∘fullBaseIncl (Q:=Q) V∘(A u).path:=by
    funext t;exact (targetCoreHomeo E hE).apply_symm_apply _
  rw [he] at hP;exact hP
end GeneralMultibrot.ActualPrimitiveBaseCompactFamily
#print axioms GeneralMultibrot.ActualPrimitiveBaseCompactFamily.actual_base_compact_family
