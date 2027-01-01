/-
The actual open proper class reflects to the compact endpoint-added
class in finitely or infinitely many disjoint broad Jordan disks.
This is an exact statement about genuine physical paths; no
unproved abstract class-equivalence principle is used.
-/
module
public import GeneralMultibrot.ActualPrimitiveClosedCompactDeform
public import GeneralMultibrot.ActualPrimitiveProperHomotopyEndRecovery
@[expose] public section
noncomputable section
open Set Topology Metric Function
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
open GeneralMultibrot.ActualPrimitiveCompactSpliceRecovery
open GeneralMultibrot.ActualPrimitiveCompactCapFamily
open GeneralMultibrot.ActualPrimitiveClosedCompactDeform
open GeneralMultibrot.ActualPrimitiveProperHomotopyEndRecovery
namespace GeneralMultibrot.ActualPrimitiveCompactClassReflection
set_option maxHeartbeats 4300000
variable {ι:Type*}(E:ι→ℂ≃ₜℂ)(B:ι→ℝ)
variable (hB:∀k,1<B k)(hDis:Pairwise (Disjoint on broad E B))
variable (γ η:C(I₀,ℂ))(i j:ι)
variable (hG0:‖(E i).symm (γ 0)‖=1)(hG1:‖(E j).symm (γ 1)‖=1)
variable (hGi:∀t:I₀,t≠0→t≠1→γ t∈ext E)
variable (hEi:∀t:I₀,t≠0→t≠1→η t∈ext E)
variable (H:I₀×J→ext E)(hH:IsProperMap H)
variable (hH0:∀t:J,(H (0,t):ℂ)=γ (clos t))
variable (hH1:∀t:J,(H (1,t):ℂ)=η (clos t))

lemma initial_low (h:‖(E i).symm (γ 0)‖=1):
    ∀ε>0,∃δ>0,∀t:J,(t:ℝ)<δ→‖(E i).symm (γ (clos t))‖<1+ε:=by
  intro ε hε
  let f:I₀→ℝ:=fun t=>‖(E i).symm (γ t)‖
  have hf:Continuous f:=((E i).symm.continuous.comp γ.continuous).norm
  obtain ⟨δ,hδ,hD⟩:=Metric.continuousAt_iff.1 (hf.continuousAt (x:=(0:I₀))) ε hε
  refine ⟨δ,hδ,fun t ht=>?_⟩
  have hDist:dist (clos t) (0:I₀)<δ:=by change dist (t:ℝ) 0<δ;simpa [Real.dist_eq,abs_of_nonneg t.property.1.le] using ht
  have hh:=hD hDist
  change dist ‖(E i).symm (γ (clos t))‖ ‖(E i).symm (γ 0)‖<ε at hh
  rw [h,Real.dist_eq] at hh
  linarith [(abs_lt.1 hh).2]
lemma initial_high(h:‖(E j).symm (γ 1)‖=1):
    ∀ε>0,∃δ>0,∀t:J,1-δ<(t:ℝ)→‖(E j).symm (γ (clos t))‖<1+ε:=by
  intro ε hε
  let f:I₀→ℝ:=fun t=>‖(E j).symm (γ t)‖
  have hf:Continuous f:=((E j).symm.continuous.comp γ.continuous).norm
  obtain ⟨δ,hδ,hD⟩:=Metric.continuousAt_iff.1 (hf.continuousAt (x:=(1:I₀))) ε hε
  refine ⟨δ,hδ,fun t ht=>?_⟩
  have hDist:dist (clos t) (1:I₀)<δ:=by
    change dist (t:ℝ) 1<δ
    rw [Real.dist_eq,abs_of_neg (sub_neg.2 t.property.2)]
    linarith
  have hh:=hD hDist
  change dist ‖(E j).symm (γ (clos t))‖ ‖(E j).symm (γ 1)‖<ε at hh
  rw [h,Real.dist_eq] at hh
  linarith [(abs_lt.1 hh).2]

/-- Matching the same open proper class forces the other compact
path to land on exactly the same original physical end, not a
different disjoint disk. -/
lemma low_endpoint_exact (η:C(I₀,ℂ))(i:ι)
    (hn:∀t:J,1<‖(E i).symm (η (clos t))‖)
    (hNear:∀ε>0,∃δ>0,∀t:J,(t:ℝ)<δ→‖(E i).symm (η (clos t))‖<1+ε):
    ‖(E i).symm (η 0)‖=1:=by
  let f:I₀→ℝ:=fun t=>‖(E i).symm (η t)‖
  have hf:Continuous f:=((E i).symm.continuous.comp η.continuous).norm
  apply le_antisymm
  · by_contra! he
    let ε:=(f 0-1)/3
    have hε:0<ε:=by dsimp [ε,f];linarith
    obtain ⟨δ,hδ,hD⟩:=hNear ε hε
    obtain ⟨τ,hτ,hT⟩:=Metric.continuousAt_iff.1 (hf.continuousAt (x:=(0:I₀))) ε hε
    let t:J:=⟨min 1 (min δ τ)/2,half_pos (lt_min one_pos (lt_min hδ hτ)),by
      linarith [min_le_left (1:ℝ) (min δ τ)]⟩
    have htδ:(t:ℝ)<δ:=by
      change min 1 (min δ τ)/2<δ
      linarith [(min_le_right (1:ℝ) (min δ τ)).trans (min_le_left δ τ)]
    have htτ:(t:ℝ)<τ:=by
      change min 1 (min δ τ)/2<τ
      linarith [(min_le_right (1:ℝ) (min δ τ)).trans (min_le_right δ τ)]
    have hDist:dist (clos t) (0:I₀)<τ:=by change dist (t:ℝ) 0<τ;simpa [Real.dist_eq,abs_of_nonneg t.property.1.le] using htτ
    have hh:=hT hDist
    change dist ‖(E i).symm (η (clos t))‖ ‖(E i).symm (η 0)‖<ε at hh
    rw [Real.dist_eq] at hh
    have hlow:=hD t htδ
    dsimp [ε,f] at *
    linarith [(abs_lt.1 hh).1]
  · by_contra! he
    let ε:=(1-f 0)/2
    have hε:0<ε:=by dsimp [ε,f];linarith
    obtain ⟨δ,hδ,hD⟩:=Metric.continuousAt_iff.1 (hf.continuousAt (x:=(0:I₀))) ε hε
    let t:J:=⟨min 1 δ/2,half_pos (lt_min one_pos hδ),by linarith [min_le_left (1:ℝ) δ]⟩
    have ht:(t:ℝ)<δ:=by change min 1 δ/2<δ;linarith [min_le_right (1:ℝ) δ]
    have hDist:dist (clos t) (0:I₀)<δ:=by change dist (t:ℝ) 0<δ;simpa [Real.dist_eq,abs_of_nonneg t.property.1.le] using ht
    have hh:=hD hDist
    change dist ‖(E i).symm (η (clos t))‖ ‖(E i).symm (η 0)‖<ε at hh
    rw [Real.dist_eq] at hh
    have hP:=hn t
    dsimp [ε,f] at *
    linarith [(abs_lt.1 hh).2]

lemma high_endpoint_exact (η:C(I₀,ℂ))(j:ι)
    (hn:∀t:J,1<‖(E j).symm (η (clos t))‖)
    (hNear:∀ε>0,∃δ>0,∀t:J,1-δ<(t:ℝ)→‖(E j).symm (η (clos t))‖<1+ε):
    ‖(E j).symm (η 1)‖=1:=by
  let z:C(I₀,ℂ):=⟨fun t=>η (reverseI t),η.continuous.comp reverseI_cont⟩
  have hN(t:J):1<‖(E j).symm (z (clos t))‖:=by
    change 1<‖(E j).symm (η (reverseI (clos t)))‖
    rw [reverseI_clos]
    exact hn _
  have hL:∀ε>0,∃δ>0,∀t:J,(t:ℝ)<δ→‖(E j).symm (z (clos t))‖<1+ε:=by
    intro ε hε
    obtain ⟨δ,hδ,hD⟩:=hNear ε hε
    refine ⟨δ,hδ,fun t ht=>?_⟩
    change ‖(E j).symm (η (reverseI (clos t)))‖<1+ε
    rw [reverseI_clos]
    exact hD _ (by change 1-δ<1-(t:ℝ);linarith)
  have he:=low_endpoint_exact E z j hN hL
  change ‖(E j).symm (η (reverseI 0))‖=1 at he
  simpa using he

lemma cap_slice_eq (l r:J)(hlr:(l:ℝ)<r)(s:I₀)
    (u:C(I₀,ℂ))(hu:∀t:I₀,t≠0→t≠1→u t∈ext E)
    (hEq:∀t:J,(H (s,t):ℂ)=u (clos t))(t:I₀):
    cap E H i j l r hlr (s,t)=cap E (fun z=>opened E u hu z.2) i j l r hlr (1,t):=by
  have hEq'(v:J):H (s,v)=opened E u hu v:=Subtype.ext (hEq v)
  unfold cap
  split_ifs with he he'
  · unfold capLeft
    rw [hEq']
  · unfold capMid
    rw [hEq']
  · unfold capRight
    rw [hEq']

include hB hDis hG0 hG1 hGi hEi hH hH0 hH1 in
theorem actual_open_to_compact_class:CompactHom E γ η:=by
  have hLow:=actual_uniform_low_end E B hB hDis H hH i (by
    intro ε hε
    obtain ⟨δ,hδ,hD⟩:=initial_low E γ i hG0 ε hε
    exact ⟨δ,hδ,fun t ht=>by rw [hH0];exact hD t ht⟩)
  have hHigh:=actual_uniform_high_end E B hB hDis H hH j (by
    intro ε hε
    obtain ⟨δ,hδ,hD⟩:=initial_high E γ j hG1 ε hε
    exact ⟨δ,hδ,fun t ht=>by rw [hH0];exact hD t ht⟩)
  have hE0:‖(E i).symm (η 0)‖=1:=low_endpoint_exact E η i
    (fun t=>by rw [←hH1];exact norm_ext E (H (1,t)) i) (by
      intro ε hε;obtain ⟨δ,hδ,hD⟩:=hLow ε hε
      exact ⟨δ,hδ,fun t ht=>by rw [←hH1];exact hD 1 t ht⟩)
  have hE1:‖(E j).symm (η 1)‖=1:=high_endpoint_exact E η j
    (fun t=>by rw [←hH1];exact norm_ext E (H (1,t)) j) (by
      intro ε hε;obtain ⟨δ,hδ,hD⟩:=hHigh ε hε
      exact ⟨δ,hδ,fun t ht=>by rw [←hH1];exact hD 1 t ht⟩)
  obtain ⟨δ,hδ,hL⟩:=hLow (B i-1) (sub_pos.2 (hB i))
  obtain ⟨τ,hτ,hR⟩:=hHigh (B j-1) (sub_pos.2 (hB j))
  let e:=min (min δ τ) (1/4)/2
  have hep:0<e:=half_pos (lt_min (lt_min hδ hτ) (by norm_num))
  have heSmall:e≤(1:ℝ)/8:=by dsimp [e];linarith [min_le_right (min δ τ) (1/4:ℝ)]
  have heδ:e<δ:=by dsimp [e];linarith [(min_le_left (min δ τ) (1/4:ℝ)).trans (min_le_left δ τ)]
  have heτ:e<τ:=by dsimp [e];linarith [(min_le_left (min δ τ) (1/4:ℝ)).trans (min_le_right δ τ)]
  let l:J:=⟨e,hep,by linarith⟩
  let r:J:=⟨1-e,by linarith,by linarith⟩
  have hlr:(l:ℝ)<r:=by change e<1-e;linarith
  have hCutL(s:I₀):(H (s,l):ℂ)∈broad E B i:=by
    apply (mem_broad_iff E B i _).2
    have hh:=hL s l heδ
    linarith
  have hCutR(s:I₀):(H (s,r):ℂ)∈broad E B j:=by
    apply (mem_broad_iff E B j _).2
    have hh:=hR s r (by change 1-τ<1-e;linarith)
    linarith
  have hPathL (z:C(I₀,ℂ))(s:I₀)(h0:‖(E i).symm (z 0)‖=1)
      (hZ:∀t:J,(H (s,t):ℂ)=z (clos t)) (t:I₀)(ht:(t:ℝ)≤l):z t∈broad E B i:=by
    apply (mem_broad_iff E B i _).2
    by_cases he:t=0
    · rw [he,h0];exact (hB i).le
    let v:J:=⟨t,lt_of_le_of_ne t.property.1 (fun he'=>he (Subtype.ext he'.symm)),ht.trans_lt l.property.2⟩
    have hev:clos v=t:=Subtype.ext rfl
    have hh:=hL s v (ht.trans_lt heδ)
    rw [hZ,hev] at hh
    linarith
  have hPathR (z:C(I₀,ℂ))(s:I₀)(h1:‖(E j).symm (z 1)‖=1)
      (hZ:∀t:J,(H (s,t):ℂ)=z (clos t)) (t:I₀)(ht:(r:ℝ)≤t):z t∈broad E B j:=by
    apply (mem_broad_iff E B j _).2
    by_cases he:t=1
    · rw [he,h1];exact (hB j).le
    let v:J:=⟨t,r.property.1.trans_le ht,lt_of_le_of_ne t.property.2 (fun he'=>he (Subtype.ext he'))⟩
    have hev:clos v=t:=Subtype.ext rfl
    have hh:=hR s v (by change 1-τ<(t:ℝ);change 1-e≤(t:ℝ) at ht;linarith)
    rw [hZ,hev] at hh
    linarith
  let M:C(I₀×I₀,ℂ):=⟨cap E H i j l r hlr,cap_cont E H hH.continuous i j l r hlr⟩
  have hm:∀s,CompactProper E (M.curry s):=fun s=>by
    have hE:=cap_ends E H i j l r hlr s
    exact ⟨mem_iUnion.2 ⟨i,hE.1⟩,mem_iUnion.2 ⟨j,hE.2⟩,cap_interior E H i j l r hlr B hB hDis hCutL hCutR s⟩
  obtain ⟨A,hA0,hA1,hAP⟩:=actual_closed_deform E γ i j l r hlr hG0 hG1 hGi B hB hDis
    (hPathL γ 0 hG0 hH0) (hPathR γ 0 hG1 hH0)
  obtain ⟨Z,hZ0,hZ1,hZP⟩:=actual_closed_deform E η i j l r hlr hE0 hE1 hEi B hB hDis
    (hPathL η 1 hE0 hH1) (hPathR η 1 hE1 hH1)
  have hA:CompactHom E γ (M.curry 0):=compactHom_iff E |>.2 ⟨A,hA0,fun t=>
    (hA1 t).trans ((cap_slice_eq E i j H l r hlr 0 γ hGi hH0 t).symm),hAP⟩
  have hZ:CompactHom E η (M.curry 1):=compactHom_iff E |>.2 ⟨Z,hZ0,fun t=>
    (hZ1 t).trans ((cap_slice_eq E i j H l r hlr 1 η hEi hH1 t).symm),hZP⟩
  have hM:CompactHom E (M.curry 0) (M.curry 1):=compactHom_iff E |>.2 ⟨M,fun _=>rfl,fun _=>rfl,hm⟩
  exact ContinuousMap.HomotopicWith.trans (ContinuousMap.HomotopicWith.trans hA hM) (ContinuousMap.HomotopicWith.symm hZ)
end GeneralMultibrot.ActualPrimitiveCompactClassReflection
#print axioms GeneralMultibrot.ActualPrimitiveCompactClassReflection.actual_open_to_compact_class
