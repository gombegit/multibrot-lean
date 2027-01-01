/- Finite true QC point correction in the literal pairwise
disjoint corresponding open puzzle cells. Every corrected
cell is preserved as a set. Any point in the common ray
graph is fixed; no comparison of filled continua is used. -/
module
public import GeneralMultibrot.ActualAKLSCompactPointMotion
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open GeneralMultibrot.RigidityLocalQC GeneralMultibrot.ActualAKLSCompactPointMotion
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2500000

/-- A homeomorphism fixing the actual complement carries its
chosen open cell exactly onto itself. -/
theorem actual_homeomorph_image_of_fixed_complement (H:ℂ≃ₜℂ)(U:Set ℂ)
    (hFix:∀z∉U,H z=z):H '' U=U:=by
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    by_contra h
    have he:H (H w)=H w:=hFix _ h
    have he':H w=w:=H.injective he
    exact h (by rwa[he'])
  · intro hz
    let w:=H.symm z
    have he:H w=z:=H.apply_symm_apply _
    have hw:w∈U:=by
      by_contra h
      exact h (by rwa[←(hFix _ h),he])
    exact ⟨w,hw,he⟩

theorem actual_QC_disjoint_cell_point_correction {ι:Type*}[Fintype ι]
    (U:ι→Set ℂ)(x y:ι→ℂ)
    (hU:∀i,IsOpen (U i))(hC:∀i,IsConnected (U i))
    (hDis:Pairwise (Disjoint on U))
    (hx:∀i,x i∈U i)(hy:∀i,y i∈U i):
    ∃H:ℂ→ℂ,∃β:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic H β∧(∀i,H (x i)=y i)∧
      (∀z∉⋃i,U i,H z=z)∧∀i,H '' U i=U i:=by
  classical
  have Move(i:ι):CanMove (U i) (x i) (y i):=actual_qc_move_inside_open_component (hU i) (hC i) (hx i) (hy i)
  choose F β hF hFx hFix using (fun i=>show ∃H:ℂ→ℂ,∃β:NoWanderingDomains.BeltramiCoeff,
    NoWanderingDomains.IsQCAnalytic H β∧H (x i)=y i∧∀z∉U i,H z=z from Move i)
  have hFpres(i k:ι):F i '' U k=U k:=by
    by_cases e:i=k
    · subst k
      exact actual_homeomorph_image_of_fixed_complement ((hF i).1.1.homeomorph (F i)) (U i) (hFix i)
    · ext z
      constructor
      · rintro ⟨w,hw,rfl⟩
        have hw':w∉U i:=fun he=>disjoint_left.1 (hDis e) he hw
        rwa[hFix i w hw']
      · intro hz
        have hz':z∉U i:=fun he=>disjoint_left.1 (hDis e) he hz
        exact ⟨z,hz,hFix i z hz'⟩
  have h(i:Finset ι):∃H:ℂ→ℂ,∃βH:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic H βH∧
      (∀k,H (x k)=if k∈i then y k else x k)∧
      (∀z,(∀k∈i,z∉U k)→H z=z)∧∀k,H '' U k=U k:=by
    induction i using Finset.induction_on with
    | empty=>
      obtain ⟨β,hβ⟩:=qc_affine (a:=1) one_ne_zero 0
      exact ⟨(fun z:ℂ=>z),β,by simpa only[one_mul,add_zero] using hβ,by simp,by simp,by simp⟩
    | @insert i s hi ih=>
      obtain ⟨G,βG,hG,hGx,hGFix,hGpres⟩:=ih
      obtain ⟨βH,hH⟩:=qc_comp (hF i) hG
      refine ⟨F i∘G,βH,hH,?_,?_,?_⟩
      · intro k
        by_cases e:k=i
        · subst k
          simp only[Function.comp_apply,hGx,hi,if_false,hFx,Finset.mem_insert_self,if_true]
        · have hx':x k∉U i:=fun he=>disjoint_left.1 (hDis (Ne.symm e)) he (hx k)
          have hy':y k∉U i:=fun he=>disjoint_left.1 (hDis (Ne.symm e)) he (hy k)
          simp only[Function.comp_apply,hGx,Finset.mem_insert,e,false_or]
          split_ifs with hk
          · exact hFix i _ hy'
          · exact hFix i _ hx'
      · intro z hz
        have hGz:=hGFix z (fun k hk=>hz k (Finset.mem_insert_of_mem hk))
        simp only[Function.comp_apply,hGz]
        exact hFix i z (hz _ (Finset.mem_insert_self _ _))
      · intro k
        rw[image_comp,hGpres,hFpres]
  obtain ⟨H,βH,hH,hMark,hOutside,hPres⟩:=h Finset.univ
  refine ⟨H,βH,hH,?_,?_,hPres⟩
  · intro i;simpa using hMark i
  · intro z hz
    exact hOutside z (fun i hi hzU=>hz (mem_iUnion.2 ⟨i,hzU⟩))

end GeneralMultibrot.ActualNormalizedFilledEnd
