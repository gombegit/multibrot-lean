/- The finitely many genuine old full compact holes may each be
clamped outward after selecting ONE actual younger-hole point
in each. On their exterior the resulting physical map is
homotopic to the identity with support in disjoint actual Jordan
neighborhoods. Each selected cap is preserved throughout. -/
module
public import GeneralMultibrot.ActualDLFiniteOldHoleClamp
public import GeneralMultibrot.ActualDLOldHoleClamp
public import GeneralMultibrot.ActualPrimitiveCycleNeighborhoods
public import Mathlib.Topology.Homotopy.Basic
@[expose] public section
noncomputable section
open Set Filter Topology Complex Metric Function Bornology unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.ActualCircleEnergySeparation
open GeneralMultibrot.ActualDLOldHoleClamp
open GeneralMultibrot.ActualJordanRadialRetraction
open GeneralMultibrot.ActualPrimitiveCycleNeighborhoods
namespace GeneralMultibrot.ActualDLFiniteOldHoleClamp
set_option maxHeartbeats 3500000

/-- The exact global re-marking of the physically refined
punctured domain, with a true controlled homotopy on the old
punctured domain. Given actual disjoint round disks, all
thermodynamical constants and orders play no role. -/
theorem actual_finite_old_hole_clamp_with_fixed_exterior {p:ℕ}{V L:Set ℂ}{K:Fin p→Set ℂ}
    (hL:L⊆⋃i,K i)(hK:∀i,IsCompact (K i))(hKc:∀i,IsPreconnected (K i))
    (a:Fin p→ℂ)(ha:∀i,a i∈K i∩L)
    (φ θ:Fin p→ℂ→ℂ)(E:∀i,ExteriorPair (K i) (φ i) (θ i))
    (R:Fin p→ℝ)(hR:∀i,1<R i)
    (hDV:∀i,closure (roundInside (K i) (θ i) (R i))⊆V)
    (hDDis:Pairwise fun i j=>Disjoint (closure (roundInside (K i) (θ i) (R i))) (closure (roundInside (K j) (θ j) (R j)))) :
    ∃C:OldClamp V L K,C.D=(fun i=>roundInside (K i) (θ i) (R i))∧
      (∀z∈V\L,∀i,C.r z∉C.D i)∧
      (∀z, (∀i,z∉C.D i)→C.r z=z)∧
      ∀t:I,∀z:↥(V\⋃i,K i),(∀i,(z:ℂ)∉C.D i)→C.hom (t,z)=z:=by
  classical
  let D:Fin p→Set ℂ:=fun i=>roundInside (K i) (θ i) (R i)
  let Y:=V\⋃i,K i
  let X:=V\L
  have hYX:Y⊆X:=fun z hz=>⟨hz.1,fun h=>hz.2 (hL h)⟩
  have hGeo(i:Fin p):=actual_round_disk_jordan (hK i) (hKc i) ⟨a i,(ha i).1⟩ (E i) (hR i)
  have hKD(i:Fin p):K i⊆D i:=(hGeo i).2.1
  have hDFr(i:Fin p):frontier (D i)={z|ordinaryNorm (K i) (θ i) z=R i}:=by
    ext z
    rw[(hGeo i).2.2.2]
    constructor
    · rintro ⟨w,hw,rfl⟩
      have hwE:w∈GeneralMultibrot.ExteriorWinding.exterior:=show 1<‖w‖ from
        (mem_sphere_zero_iff_norm.1 hw).symm ▸ hR i
      change ordinaryNorm _ _ _=_
      rw[ordinaryNorm,if_neg ((E i).phi_maps hwE),(E i).left _ hwE,mem_sphere_zero_iff_norm.1 hw]
    · intro hz
      have hzK:z∉K i:=fun he=>by simp[ordinaryNorm,he] at hz;linarith [hR i]
      exact ⟨θ i z,mem_sphere_zero_iff_norm.2 (by simpa[ordinaryNorm,hzK] using hz),(E i).right z hzK⟩
  choose D0 hCenter using fun i=>actual_round_centered_coordinates (hK i) (hKc i) (ha i).1 (E i) (hR i)
  choose S hS0 hSFix hSCap hS1 using fun i=>actual_round_exterior_push (hK i) (E i) (hR i)
  let r₀(i:Fin p):ℂ→ℂ:=(D0 i).innerClamp
  have hXa(i:Fin p){z:ℂ}(hz:z∈X):z≠(D0 i).center:=fun he=>hz.2 (show z∈L from (he.trans (hCenter i)).symm ▸ (ha i).2)
  have hrc(i:Fin p):ContinuousOn (r₀ i) X:=(D0 i).innerClamp_continuousOn.mono (fun z hz=>hXa i hz)
  have hR0Fix(i:Fin p){z:ℂ}(hz:z∉D i):r₀ i z=z:=(D0 i).innerClamp_fix hz
  have hR0Fr(i:Fin p){z:ℂ}(hz:z∈X)(hzi:z∈D i):r₀ i z∈frontier (D i):=(D0 i).innerClamp_frontier hzi (hXa i hz)
  let r:ℂ→ℂ:=fun z=>z+∑i:Fin p,(r₀ i z-z)
  have hrcFull:ContinuousOn r X:=continuous_id.continuousOn.add
    (continuousOn_finsetSum _ fun i _=>(hrc i).sub continuous_id.continuousOn)
  have hROut(z:ℂ)(hz:∀i,z∉D i):r z=z:=by simp[r,hR0Fix,hz]
  have hRAt(i:Fin p){z:ℂ}(hz:z∈closure (D i)):r z=r₀ i z:=by
    have hSum:∑j:Fin p,(r₀ j z-z)=r₀ i z-z:=by
      apply Finset.sum_eq_single i
      · intro j _ hj
        have hn:z∉D j:=fun he=>disjoint_left.1 (hDDis hj) (subset_closure he) hz
        rw[hR0Fix j hn,sub_self]
      · simp
    dsimp[r];rw[hSum];abel
  have hRMap:MapsTo r X Y:=by
    intro z hz
    by_cases h:∃i,z∈D i
    · obtain ⟨i,hi⟩:=h
      rw[hRAt i (subset_closure hi)]
      have hfr:=hR0Fr i hz hi
      refine ⟨hDV i (frontier_subset_closure hfr),?_⟩
      intro he;obtain ⟨j,hj⟩:=mem_iUnion.1 he
      by_cases hij:i=j
      · subst j
        exact ((hGeo i).1.isOpen.frontier_eq ▸ hfr).2 (hKD i hj)
      · exact disjoint_left.1 (hDDis hij) (frontier_subset_closure hfr) (subset_closure (hKD j hj))
    · rw[hROut z (fun i hi=>h ⟨i,hi⟩)]
      exact ⟨hz.1,by intro hz';obtain ⟨i,hi⟩:=mem_iUnion.1 hz';exact h ⟨i,hKD i hi⟩⟩
  have hRCap(i:Fin p){z:ℂ}(hz:z∈X)(hzi:z∈closure (D i)):r z∈closure (D i):=by
    rw[hRAt i hzi]
    by_cases h:z∈D i
    · exact frontier_subset_closure (hR0Fr i hz h)
    · rw[hR0Fix i h];exact hzi
  have hRNot(i:Fin p){z:ℂ}(hz:z∈X):r z∉D i:=by
    by_cases h:∃j,z∈D j
    · obtain ⟨j,hj⟩:=h
      rw[hRAt j (subset_closure hj)]
      have hfr:=hR0Fr j hz hj
      by_cases hij:j=i
      · subst j;exact ((hGeo i).1.isOpen.frontier_eq ▸ hfr).2
      · intro hi;exact disjoint_left.1 (hDDis hij) (frontier_subset_closure hfr) (subset_closure hi)
    · rw[hROut z (fun i hi=>h ⟨i,hi⟩)];exact fun hi=>h ⟨i,hi⟩
  let rY:C(Y,Y):=⟨fun z=>⟨r z,hRMap (hYX z.2)⟩,
    (hrcFull.comp_continuous continuous_subtype_val (fun z=>hYX z.2)).subtype_mk _⟩
  let atHole(i:Fin p):Y→↥(K i)ᶜ:=fun z=>⟨z,fun he=>z.2.2 (mem_iUnion.2 ⟨i,he⟩)⟩
  let s₀(i:Fin p)(t:I)(z:Y):ℂ:=S i (t,atHole i z)
  have hAtHole(i:Fin p):Continuous (atHole i):=continuous_subtype_val.subtype_mk _
  have hs0c(i:Fin p):Continuous (fun q:I×Y=>s₀ i q.1 q.2):=
    continuous_subtype_val.comp ((S i).continuous.comp (continuous_fst.prodMk
      ((hAtHole i).comp continuous_snd)))
  have hs0F(i:Fin p)(t:I)(z:Y)(hz:(z:ℂ)∉D i):s₀ i t z=z:=congrArg Subtype.val (hSFix i t (atHole i z) hz)
  let s:I×Y→ℂ:=fun q=>q.2+∑i:Fin p,(s₀ i q.1 q.2-q.2)
  have hsc:Continuous s:=by
    dsimp[s]
    have hc:Continuous (fun q:I×Y=>(q.2:ℂ)):=continuous_subtype_val.comp continuous_snd
    exact hc.add (continuous_finsetSum _ (fun i _=>(hs0c i).sub hc))
  have hSOut(t:I)(z:Y)(hz:∀i,(z:ℂ)∉D i):s (t,z)=z:=by simp[s,hs0F,hz]
  have hSAt(i:Fin p)(t:I)(z:Y)(hz:(z:ℂ)∈closure (D i)):s (t,z)=s₀ i t z:=by
    have hSum:∑j:Fin p,(s₀ j t z-z)=s₀ i t z-z:=by
      apply Finset.sum_eq_single i
      · intro j _ hj
        have hn:(z:ℂ)∉D j:=fun he=>disjoint_left.1 (hDDis hj) (subset_closure he) hz
        rw[hs0F j t z hn,sub_self]
      · simp
    dsimp[s];rw[hSum];abel
  have hSC0(i:Fin p)(t:I)(z:Y)(hz:(z:ℂ)∈closure (D i)):s₀ i t z∈closure (D i):=by
    rw[(hGeo i).2.2.1] at hz ⊢
    exact hSCap i t (atHole i z) hz
  have hSC0K(i:Fin p)(t:I)(z:Y):s₀ i t z∉K i:=(S i (t,atHole i z)).2
  have hSMap(q:I×Y):s q∈Y:=by
    rcases q with ⟨t,z⟩
    by_cases h:∃i,(z:ℂ)∈D i
    · obtain ⟨i,hi⟩:=h
      have hCap:=hSC0 i t z (subset_closure hi)
      rw[hSAt i t z (subset_closure hi)]
      refine ⟨hDV i hCap,?_⟩
      intro he;obtain ⟨j,hj⟩:=mem_iUnion.1 he
      by_cases hij:i=j
      · subst j;exact hSC0K i t z hj
      · exact disjoint_left.1 (hDDis hij) hCap (subset_closure (hKD j hj))
    · rw[hSOut t z (fun i hi=>h ⟨i,hi⟩)];exact z.2
  have hSCapFull(i:Fin p)(t:I)(z:Y)(hz:(z:ℂ)∈closure (D i)):s (t,z)∈closure (D i):=by
    rw[hSAt i t z hz];exact hSC0 i t z hz
  have hSFinal(z:Y)(i:Fin p):s (1,z)∉D i:=by
    by_cases h:∃j,(z:ℂ)∈D j
    · obtain ⟨j,hj⟩:=h
      have hjFr:s₀ j 1 z∈frontier (D j):= (hDFr j).symm ▸ (show s₀ j 1 z∈{z|ordinaryNorm (K j) (θ j) z=R j} from hS1 j (atHole j z) hj)
      rw[hSAt j 1 z (subset_closure hj)]
      by_cases hij:j=i
      · subst j;exact ((hGeo i).1.isOpen.frontier_eq ▸ hjFr).2
      · exact fun hi=>disjoint_left.1 (hDDis hij) (frontier_subset_closure hjFr) (subset_closure hi)
    · rw[hSOut 1 z (fun i hi=>h ⟨i,hi⟩)];exact fun hi=>h ⟨i,hi⟩
  let SY:C(I×Y,Y):=⟨fun q=>⟨s q,hSMap q⟩,hsc.subtype_mk _⟩
  have hSY0(z:Y):SY (0,z)=z:=by
    apply Subtype.ext
    have h0(i:Fin p):s₀ i 0 z=z:=congrArg Subtype.val (hS0 i (atHole i z))
    simp[SY,s,h0]
  let SY1:C(Y,Y):=⟨fun z=>SY (1,z),SY.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let H:ContinuousMap.Homotopy (ContinuousMap.id Y) SY1:=⟨SY,hSY0,fun _=>rfl⟩
  let H':ContinuousMap.Homotopy rY SY1:=⟨rY.comp SY,fun z=>by change rY (SY (0,z))=rY z;rw[hSY0],
    fun z=>by apply Subtype.ext;exact hROut _ (hSFinal z)⟩
  let HH:=H.trans H'.symm
  have hCapHH:∀i,∀t:I,∀z:Y,(z:ℂ)∈closure (D i)→(HH (t,z):ℂ)∈closure (D i):=by
    intro i t z hz
    change (HH (t,z):ℂ)∈closure (D i)
    rw[ContinuousMap.Homotopy.trans_apply]
    split_ifs with ht
    · exact hSCapFull i _ z hz
    · exact hRCap i (hYX (hSMap _)) (hSCapFull i _ z hz)
  let C:OldClamp V L K:=⟨D,hKD,fun i=>(hGeo i).1.isOpen,hDV,hDDis,r,hrcFull,hRMap,
    fun i z hz=>hRCap i ⟨hDV i hz.1,hz.2⟩ hz.1,HH.toContinuousMap,HH.apply_zero,
    fun z=>congrArg Subtype.val (HH.apply_one z),hCapHH⟩
  refine ⟨C,rfl,(fun z hz i=>hRNot i hz),hROut,?_⟩
  intro t z hz
  apply Subtype.ext
  change (HH (t,z):ℂ)=z
  rw[ContinuousMap.Homotopy.trans_apply]
  split_ifs with ht
  · exact hSOut _ z hz
  · change r (s (_,z))=z
    rw[hSOut _ z hz,hROut _ hz]

end GeneralMultibrot.ActualDLFiniteOldHoleClamp
