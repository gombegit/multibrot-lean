/-  Explicit finite unitriangular separation of a nontrivial free word.
The sign of each maximal constant-letter run is constant by reducedness,
and each positive run length is retained. -/
module
public import GeneralMultibrot.ActualB13FreeGroupMatrixFiltration
public import GeneralMultibrot.ActualB13FreeRunMatrixDetection
public import Mathlib.Data.List.Chain
public import Mathlib.Algebra.BigOperators.Group.List.Basic
@[expose] public section
noncomputable section
open Matrix
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2500000

/-- A run keeps its literal signed letter and length minus one. -/
theorem actual_free_run_grouping {α:Type*}[DecidableEq α]
    (L:List (α×Bool))(hL:FreeGroup.IsReduced L):
    ∃S:List ((α×Bool)×ℕ),
      S.flatMap (fun r=>List.replicate (r.2+1) r.1)=L ∧
      S.IsChain (fun a b=>a.1.1≠b.1.1) ∧
      S.head?.map Prod.fst=L.head?:=by
  induction L with
  | nil=>exact ⟨[],rfl,List.isChain_nil,rfl⟩
  | cons a L ih=>
    have hc:List.IsChain (fun x y:α×Bool=>x.1=y.1→x.2=y.2) (a::L):=hL
    have htail:FreeGroup.IsReduced L:=hc.tail
    obtain ⟨S,hFlat,hAdj,hHead⟩:=ih htail
    cases S with
    | nil=>
      have hnil:L=[]:=by simpa using hFlat.symm
      subst L
      exact ⟨[(a,0)],by simp,List.IsChain.singleton _,by simp⟩
    | cons b S=>
      have hB:L=List.replicate (b.2+1) b.1++S.flatMap (fun r=>List.replicate (r.2+1) r.1):=by
        simpa only[List.flatMap_cons] using hFlat.symm
      have hBL:L=b.1::(List.replicate b.2 b.1++S.flatMap (fun r=>List.replicate (r.2+1) r.1)):=by
        simpa only[List.replicate_succ,List.cons_append] using hB
      have hSame (h:a.1=b.1.1):a=b.1:=by
        apply Prod.ext h
        rw[hBL] at hc
        exact (List.isChain_cons_cons.1 hc).1 h
      by_cases h:a=b.1
      · subst a
        refine ⟨(b.1,b.2+1)::S,?_,?_,by simp⟩
        · rw[List.flatMap_cons,List.replicate_succ,List.cons_append,←hB]
        · rw[List.isChain_cons] at hAdj ⊢
          exact hAdj
      · have hn:a.1≠b.1.1:=fun e=>h (hSame e)
        refine ⟨(a,0)::b::S,?_,?_,by simp⟩
        · simp only[List.flatMap_cons,←hB]
          rfl
        · exact List.isChain_cons_cons.2 ⟨hn,hAdj⟩

theorem actual_matrix_square_zero_pow {r:ℕ}(N:ZMat r)(hN:N*N=0)(n:ℕ):
    (1+N)^n=1+n•N:=by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw[pow_succ,ih]
    simp only[add_mul,one_mul,smul_mul_assoc,mul_add,mul_one,hN,smul_zero,add_zero,succ_nsmul]
    abel

def actual_runCoeff {α : Type*} (r:(α×Bool)×ℕ):ℤ:=
  if r.1.2 then Int.ofNat (r.2+1) else -(Int.ofNat (r.2+1))

theorem actual_runCoeff_nonzero {α : Type*} (r:(α×Bool)×ℕ):actual_runCoeff r≠0:=by
  rcases r with ⟨⟨a,b⟩,k⟩
  cases b <;> simp [actual_runCoeff] <;> omega

theorem actual_free_runUnit_signedPower {α:Type*}[DecidableEq α]{r:ℕ}
    (l:Fin r→α)(hAdj:∀i j:Fin r,j.val=i.val+1→l i≠l j)
    (a:α)(b:Bool)(k:ℕ):
    (↑((cond b (freeRunUnit l hAdj a) (freeRunUnit l hAdj a)⁻¹)^(k+1)):
      ZMat r)=1+actual_runCoeff ((a,b),k)•freeRunN l a:=by
  cases b
  · change (1-freeRunN l a)^(k+1)=_
    rw[sub_eq_add_neg]
    have hN:(-freeRunN l a)*(-freeRunN l a)=0:=by
      simpa only[neg_mul_neg] using freeRunN_square l hAdj a
    rw[actual_matrix_square_zero_pow _ hN]
    simp[actual_runCoeff,Int.ofNat_eq_natCast]
    noncomm_ring
  · change (1+freeRunN l a)^(k+1)=_
    rw[actual_matrix_square_zero_pow _ (freeRunN_square l hAdj a)]
    simp[actual_runCoeff,Int.ofNat_eq_natCast]

theorem actual_free_runUnit_filtration {α:Type*}[DecidableEq α]{r:ℕ}
    (l:Fin r→α)(hAdj:∀i j:Fin r,j.val=i.val+1→l i≠l j)(a:α):
    freeRunUnit l hAdj a∈matrixUnitFiltration r 1:=by
  have hN:matrixAbove 1 (freeRunN l a):=by
    intro i j h
    by_contra hn
    have e:=(freeRunN_nonzero l a hn).choose_spec.1
    omega
  change matrixAbove 1 (1+freeRunN l a-1) ∧ matrixAbove 1 (1-freeRunN l a-1)
  constructor
  · simpa only[add_comm (1:ZMat r),add_sub_cancel_right] using hN
  · have h:=matrixAbove_sub (matrixAbove_zero r 1) hN
    have he:(1-freeRunN l a-1:ZMat r)=0-freeRunN l a:=by abel
    rw[he]
    exact h

theorem actual_free_run_word_mat {α:Type*}[DecidableEq α]{r:ℕ}
    (l:Fin r→α)(hAdj:∀i j:Fin r,j.val=i.val+1→l i≠l j)
    (S:List ((α×Bool)×ℕ)):
    (↑(FreeGroup.lift (freeRunUnit l hAdj)
      (FreeGroup.mk (S.flatMap (fun R=>List.replicate (R.2+1) R.1)))):ZMat r)=
      (S.map (fun R=>1+actual_runCoeff R•freeRunN l R.1.1)).prod:=by
  induction S with
  | nil=>simp[FreeGroup.lift_mk]
  | cons R S ih=>
    rw[List.flatMap_cons,←FreeGroup.mul_mk,map_mul,Units.val_mul,ih,List.map_cons,List.prod_cons]
    rw[FreeGroup.lift_mk,List.map_replicate,List.prod_replicate]
    rcases R with ⟨⟨a,b⟩,k⟩
    rw[actual_free_runUnit_signedPower]

/-- Relate the literal ordered product to the detector's natural-prefix fold. -/
theorem actual_freeRunPrefix_take {α:Type*}[DecidableEq α]{r:ℕ}
    (l:Fin r→α)(m:Fin r→ℤ)(S:List ((α×Bool)×ℕ))(hLen:S.length=r)
    (hl:∀i:Fin r,l i=(S.get (Fin.cast hLen.symm i)).1.1)
    (hm:∀i:Fin r,m i=actual_runCoeff (S.get (Fin.cast hLen.symm i))):
    ∀k≤r,
      freeRunPrefix l m k=
        ((S.map (fun R=>1+actual_runCoeff R•freeRunN l R.1.1)).take k).prod:=by
  intro k
  induction k with
  | zero=>intro hk; rfl
  | succ k ih=>
    intro hk
    have hkr:k<r:=by omega
    rw[freeRunPrefix,dif_pos hkr,ih hkr.le]
    have hkmap : k < (S.map (fun R=>1+actual_runCoeff R•freeRunN l R.1.1)).length := by
      simpa only [List.length_map,hLen] using hkr
    rw[List.prod_take_succ _ _ hkmap]
    have e₁:=hl ⟨k,hkr⟩
    have e₂:=hm ⟨k,hkr⟩
    simp only[freeRunFactor,List.getElem_map]
    rw[e₁,e₂] <;> rfl

theorem actual_freeGroup_finite_unitriangular_separates {α:Type*}
    (w:FreeGroup α)(hw:w≠1):
    ∃r:ℕ,∃f:FreeGroup α→*(ZMat r)ˣ,
      (∀x,f x∈matrixUnitFiltration r 1)∧ f w≠1:=by
  classical
  obtain ⟨S,hW,hS,_⟩:=actual_free_run_grouping w.toWord FreeGroup.isReduced_toWord
  let r:=S.length
  have hr:0<r:=by
    by_contra h
    have he:S=[]:=List.length_eq_zero_iff.1 (by dsimp[r] at *;omega)
    rw[he] at hW
    exact hw (FreeGroup.toWord_eq_nil_iff.1 hW.symm)
  let l:Fin r→α:=fun i=>(S.get i).1.1
  let m:Fin r→ℤ:=fun i=>actual_runCoeff (S.get i)
  have hAdj:∀i j:Fin r,j.val=i.val+1→l i≠l j:=by
    intro i j e
    rw[List.isChain_iff_getElem] at hS
    have h:=hS i.val (by omega : i.val+1<S.length)
    have ej:j=⟨i.val+1,by omega⟩:=Fin.ext e
    rw[ej]
    exact h
  let F:FreeGroup α→*(ZMat r)ˣ:=FreeGroup.lift (freeRunUnit l hAdj)
  have hGen:∀a:α,F (FreeGroup.of a)∈matrixUnitFiltration r 1:=by
    intro a
    change FreeGroup.lift (freeRunUnit l hAdj) (FreeGroup.of a)∈_
    rw[FreeGroup.lift_apply_of]
    exact actual_free_runUnit_filtration l hAdj a
  have hAll:∀x:FreeGroup α,F x∈matrixUnitFiltration r 1:=by
    have hC:Subgroup.closure (Set.range (FreeGroup.of : α→FreeGroup α))≤
        (matrixUnitFiltration r 1).comap F:=by
      rw[Subgroup.closure_le]
      rintro _ ⟨a,rfl⟩
      exact hGen a
    rw[FreeGroup.closure_range_of] at hC
    intro x
    exact hC (Subgroup.mem_top x)
  refine ⟨r,F,hAll,?_⟩
  have hMat:(↑(F w):ZMat r)=freeRunPrefix l m r:=by
    change (↑(FreeGroup.lift (freeRunUnit l hAdj) w):ZMat r)=_
    have hm:=actual_free_run_word_mat l hAdj S
    rw[hW,FreeGroup.mk_toWord] at hm
    rw[hm,actual_freeRunPrefix_take l m S rfl (fun _=>rfl) (fun _=>rfl) r le_rfl]
    rw[List.take_of_length_le (by simp[r])]
  have hNonzero:=freeRunPrefix_top_right_nonzero l m (fun i=>actual_runCoeff_nonzero (S.get i))
  intro h
  rw[h,Units.val_one] at hMat
  apply hNonzero
  rw[←hMat,Matrix.one_apply]
  have he:(0:Fin (r+1))≠⟨r,by omega⟩:=by
    intro h
    have h' : (0:Fin (r+1)).val=r:=congrArg Fin.val h
    simp at h'; omega
  rw[if_neg he]

theorem actual_freeGroup_residually_nilpotent {α:Type*}
    (w:FreeGroup α)(h:∀n:ℕ,w∈(⊤:Subgroup (FreeGroup α)).lowerCentralSeries n):w=1:=by
  by_contra hn
  obtain ⟨r,f,h1,hw⟩:=actual_freeGroup_finite_unitriangular_separates w hn
  exact hw (matrixUnitFiltration_terminal (matrixUnitFiltration_lowerCentral f h1 r w (h r)))

end GeneralMultibrot.ActualNormalizedFilledEnd
