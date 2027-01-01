/- Exact physical Phase A peripheral height comparison. The only
potentially critical step is from the last (zero-containing) flower
to the first (critical-value-containing) flower. We do not use this
step for the upper comparison; all earlier steps are unramified. -/
module
public import GeneralMultibrot.ActualGRNoncriticalPeripheralWidth
public import GeneralMultibrot.ActualPhaseAFlowerAnnulus
public import GeneralMultibrot.ActualPhaseAGlobalStarWidths
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualPhaseAFlowerAnnulus GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualPhaseAGlobalStarWidths GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.ActualGRNoncriticalPeripheralWidth
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualGRAllPhasePeripheralWidth
set_option maxHeartbeats 1900000

/-- Full forward flower order except the wrap. -/
theorem actual_next_flower_image {d p q:ℕ}{c:ℂ}(L:LittleReturn d c (p*q))
    {i j:Fin p}(hij:j.val=i.val+1):
    criticalIter d c '' actualFlower L i=actualFlower L j:=by
  let f:=criticalIter d c
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨k,w,hw,rfl⟩:=mem_iUnion.mp hx
    apply mem_iUnion.mpr
    refine ⟨k,w,hw,?_⟩
    rw [hij]
    change f^[k.val*p+(i.val+1)+1] w=f (f^[k.val*p+i.val+1] w)
    rw [show k.val*p+(i.val+1)+1=(k.val*p+i.val+1)+1 by omega,iterate_succ_apply']
  · rintro hz
    obtain ⟨k,w,hw,rfl⟩:=mem_iUnion.mp hz
    refine ⟨f^[k.val*p+i.val+1] w,mem_iUnion.mpr ⟨k,mem_image_of_mem _ hw⟩,?_⟩
    change f (f^[k.val*p+i.val+1] w)=f^[k.val*p+j.val+1] w
    rw [hij,show k.val*p+(i.val+1)+1=(k.val*p+i.val+1)+1 by omega]
    simp only [iterate_succ_apply']

/-- Forward invariance of the full bouquet obstacle, including the
critical wrap. -/
theorem actual_all_flower_invariant {d p q:ℕ}{c:ℂ}(hp:0<p)(hq:0<q)
    (L:LittleReturn d c (p*q)):
    MapsTo (criticalIter d c) (⋃i:Fin p,actualFlower L i) (⋃i:Fin p,actualFlower L i):=by
  let f:=criticalIter d c
  intro z hz
  obtain ⟨i,hi⟩:=mem_iUnion.mp hz
  by_cases h:i.val+1<p
  · let j:Fin p:=⟨i.val+1,h⟩
    exact mem_iUnion.mpr ⟨j,(actual_next_flower_image L (i:=i) (j:=j) rfl) ▸ mem_image_of_mem f hi⟩
  · have he:i.val+1=p:=by have:=i.isLt;omega
    obtain ⟨k,w,hw,rfl⟩:=mem_iUnion.mp hi
    let i₀:Fin p:=⟨0,hp⟩
    apply mem_iUnion.mpr
    refine ⟨i₀,?_⟩
    change f (f^[k.val*p+i.val+1] w)∈actualFlower L i₀
    rw [show k.val*p+i.val+1=k.val*p+p by omega]
    rw [←iterate_succ_apply' f (k.val*p+p) w]
    by_cases hk:k.val+1<q
    · let l:Fin q:=⟨k.val+1,hk⟩
      exact mem_iUnion.mpr ⟨l,by
        change f^[(k.val*p+p)+1] w∈f^[l.val*p+i₀.val+1] '' littleFill L
        have hEq:l.val*p+i₀.val+1=(k.val*p+p)+1:=by dsimp[l,i₀];rw[Nat.add_mul,one_mul]
        rw[hEq]
        exact mem_image_of_mem _ hw⟩
    · have hk':k.val+1=q:=by have:=k.isLt;omega
      have hEq:k.val*p+p=p*q:=by rw[←Nat.succ_mul,show k.val.succ=q from hk',Nat.mul_comm]
      change f^[(k.val*p+p)+1] w∈actualFlower L i₀
      rw[hEq,add_comm,iterate_add_apply,iterate_one]
      exact mem_iUnion.mpr ⟨⟨0,hq⟩,by
        simpa only [Nat.zero_mul,Nat.zero_add,i₀,iterate_one] using
          mem_image_of_mem f (littleFill_return_invariant L hw)⟩

/-- The physical reservoir is backward invariant; its only finite
critical value belongs to the actual first flower. -/
theorem actual_flower_reservoir_backward {d p q:ℕ}{c:ℂ}(hd:2≤d)(hp:0<p)(hq:0<q)
    (L:LittleReturn d c (p*q))(h0:(0:ℂ)∈littleFill L):
    (criticalIter d c) ⁻¹' (flowerComplement L 1)⊆flowerComplement L 1 ∧
      c∈actualFlower L ⟨0,hp⟩ :=by
  have hc₀:c∈actualFlower L ⟨0,hp⟩:=mem_iUnion.mpr ⟨⟨0,hq⟩,by
    simpa only [Nat.zero_mul,Nat.zero_add,iterate_one,PolynomialCovering.criticalIter_zero (by omega:d>0) c] using
      mem_image_of_mem (criticalIter d c) h0⟩
  refine ⟨?_,hc₀⟩
  intro z hz
  change criticalIter d c z∈flowerComplement L 1 at hz
  refine ⟨?_,fun h=>hz.2 (actual_all_flower_invariant hp hq L h)⟩
  have hUpper:greenPotential d c (criticalIter d c z)<1:=lt_of_not_ge hz.1
  rw[greenPotential_step d hd] at hUpper
  have hdR:(2:ℝ)≤d:=by exact_mod_cast hd
  have hG:=greenPotential_nonneg d hd c z
  have hineq:=mul_le_mul_of_nonneg_right (show (1:ℝ)≤d by linarith) hG
  change ¬1≤greenPotential d c z
  simp only [one_mul] at hineq
  exact not_le_of_gt (hineq.trans_lt hUpper)

/-- Exact all-phase comparison for the actual flower domain. No
extraneous assumption about the critical inverse island is used. -/
theorem actual_all_phase_peripheral_widths_le_central {d p q:ℕ}(hd:2≤d)(hp:0<p)(hq:0<q)
    {c:ℂ}(L:LittleReturn d c (p*q))(h0:(0:ℂ)∈littleFill L)
    (hK:∀i:Fin p,IsCompact (actualFlower L i))
    (hConn:∀i:Fin p,IsConnected (actualFlower L i))
    (hFull:∀i:Fin p,IsPreconnected (actualFlower L i)ᶜ)
    (hN:∀i:Fin p,(actualFlower L i).Nontrivial)
    (hDisj:Pairwise (fun i j:Fin p=>Disjoint (actualFlower L i) (actualFlower L j)))
    {θ P:Fin p→ℂ→ℂ}{h:Fin p→ℝ}
    (A:∀i:Fin p,UniversalEnd (flowerComplement L 1) (𝓝ˢ (actualFlower L i)) (θ i) (P i) (h i)):
    ∀i:Fin p,(h i)⁻¹≤(h ⟨p-1,by omega⟩)⁻¹:=by
  let i₀:Fin p:=⟨0,hp⟩
  let im:Fin p:=⟨p-1,by omega⟩
  obtain ⟨hPre,hc₀⟩:=actual_flower_reservoir_backward hd hp hq L h0
  have hY:c∉flowerComplement L 1:=fun hz=>hz.2 (mem_iUnion.mpr ⟨i₀,hc₀⟩)
  have hStep:∀i j:Fin p,j.val=i.val+1→h j≤h i:=by
    intro i j hij
    have hne:i₀≠j:=by intro he;have hh:=congrArg Fin.val he;change 0=j.val at hh;omega
    have hAvoid:c∉actualFlower L j:=fun hj=>disjoint_left.mp (hDisj hne) hc₀ hj
    exact actual_noncritical_peripheral_height_ge hd c (hConn i) (hK j) (hConn j) (hFull j) (hN j)
      (actual_next_flower_image L hij) hAvoid hY hPre (A i) (A j)
  have hChain:∀n:ℕ,∀i:Fin p,p-1-i.val=n→h im≤h i:=by
    intro n
    induction n with
    | zero =>
      intro i hi
      have he:im=i:=Fin.ext (by dsimp[im];have:=i.isLt;omega)
      exact le_of_eq (congrArg h he)
    | succ n ih =>
      intro i hi
      have hlt:i.val+1<p:=by have:=i.isLt;omega
      let j:Fin p:=⟨i.val+1,hlt⟩
      have hj:p-1-j.val=n:=by dsimp[j];omega
      exact (ih j hj).trans (hStep i j rfl)
  intro i
  exact (inv_le_inv₀ (A i).af.h_pos (A im).af.h_pos).2 (hChain _ i rfl)

/-- The actual Phase A full finite physical flower geometry supplies
every hypothesis of the comparison. -/
theorem actual_PhaseA_all_widths_le_last {d p q:ℕ}(hd:2≤d)(hq:2≤q){c y:ℂ}
    (hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p){X:Set ℂ}
    (Lold:LittleReturn d c p)(Lnew:LittleReturn d c (p*q))
    (O:ReturnGeom Lold)(G:ReturnGeom Lnew)
    (S:CellSystem hd c 1 Lold X)
    (N:CellSystem hd c 1 Lnew (X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y)))
    (hSub:littleFill Lnew⊆littleFill Lold)
    {θ P:Fin p→ℂ→ℂ}{h:Fin p→ℝ}
    (A:∀i:Fin p,UniversalEnd (flowerComplement Lnew 1) (𝓝ˢ (actualFlower Lnew i)) (θ i) (P i) (h i)):
    ∀i:Fin p,(h i)⁻¹≤(h ⟨p-1,by have:=hy.1;omega⟩)⁻¹:=by
  have hGeo:=actual_state_next_flowers hd hq hc hy (show (0:ℝ)<1 by norm_num) Lold Lnew O G S N hSub
  have hFull:=actual_state_next_flower_full hd hq hc hy Lold Lnew O G S N hSub
  exact actual_all_phase_peripheral_widths_le_central hd hy.1 (by omega) Lnew G.zero
    (fun i=>(hGeo i).1)
    (fun i=>⟨⟨_,(hGeo i).2.2.1⟩,(hGeo i).2.1⟩)
    (fun i=>(hFull i).1) (fun i=>(hFull i).2)
    (fun i j hij=>(S.disjoint hij).mono (hGeo i).2.2.2.2.2.2 (hGeo j).2.2.2.2.2.2) A
end GeneralMultibrot.ActualGRAllPhasePeripheralWidth
