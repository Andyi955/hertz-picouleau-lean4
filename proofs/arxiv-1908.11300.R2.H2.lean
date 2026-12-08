import OMAReductions.R_arxiv_1908_11300_R2
import Mathlib
namespace HertzPicouleau
open Classical
private abbrev _IJ {α β:Sort _}:=@Function.Injective α β
private abbrev _A (a b:Bool):=Bool.and_eq_true a b
private abbrev _O (a b:Bool):=Bool.or_eq_true a b
private abbrev _F:=Bool.false_eq_true
private abbrev _N:=Bool.not_true
private abbrev _D {p:Prop} [inst:Decidable p]:=@decide_eq_true_eq p inst
private abbrev _U {p:Prop} [inst:Decidable p]:=@of_decide_eq_true p inst
private abbrev _G {α} {l:List α} {n:Nat} {i:Fin n} {h:i.1 < l.length}:=Fin.getElem_fin (a:=l) (i:=i) (h:=h)
private abbrev _LA {α} {as bs:List α}:=@List.length_append α as bs
private abbrev _LR {α} {n:Nat} {a:α}:=@List.length_replicate α n a
private abbrev _LS {α} {a:α}:=@List.length_singleton α a
private abbrev _GR {α} {l₁ l₂:List α} {i:Nat} (h:l₁.length ≤ i) {h':i < (l₁++l₂).length}:=@List.getElem_append_right α l₁ l₂ i h h'
private abbrev _GL {α} {l₁ l₂:List α} {i:Nat} (h:i < l₁.length) {h':i < (l₁++l₂).length}:=@List.getElem_append_left α i l₁ l₂ h h'
private abbrev _GE {α} {a:α} {n i:Nat} {h:i < (List.replicate n a).length}:=@List.getElem_replicate α a n i h
private abbrev _GZ {α} {a:α} {l:List α} {h:0 < (a::l).length}:=@List.getElem_cons_zero α a l h
private abbrev _MM {α β} {f:α → β} {b:β} {l:List α}:=@List.mem_map α β b f l
private abbrev _MR {m n:Nat}:=@List.mem_range m n
private abbrev _AA {α} (l₁ l₂ l₃:List α):=List.append_assoc l₁ l₂ l₃
private abbrev _AL {α} {l:List α} {p:α → Bool}:=@List.all_eq_true α p l
private abbrev _DZ {a b:Int}:=@Int.dvd_of_emod_eq_zero a b
private abbrev _TN {a:Int}:=@Int.toNat_of_nonneg a
private abbrev _SC (n m:Nat):=Nat.add_sub_cancel_left n m
private abbrev _GM {α} {l:List α} {n:Nat} (h:n < l.length):=@List.getElem_mem α l n h
private abbrev _SA {α} [Add α] [Zero α] [Std.Associative (α:=α) (·+·)] [Std.LawfulIdentity (α:=α) (·+·) 0] {l₁ l₂:List α}:=@List.sum_append α _ _ _ _ l₁ l₂
private abbrev _SR {α} [AddMonoid α] {n:Nat} {a:α}:=@List.sum_replicate α _ n a
private abbrev _MN {α} {a:α}:=@List.not_mem_nil α a
private abbrev _BE {α} [BEq α] [LawfulBEq α] {a b:α}:=@beq_iff_eq α _ _ a b
private abbrev _BS {α} [BEq α] [ReflBEq α] {a:α}:=@beq_self_eq_true α _ _ a
private abbrev _IN {c:Prop} [inst:Decidable c] {α} {a b:α} (h:¬c):=@if_neg c inst h α a b
private abbrev _IP {c:Prop} [inst:Decidable c] {α} {a b:α} (h:c):=@if_pos c inst h α a b
private abbrev _DN {c:Prop} [inst:Decidable c] {α} {t:c → α} {e:¬c → α} (h:¬c):=@dif_neg c inst h α t e
private abbrev _DP {c:Prop} [inst:Decidable c] {α} {t:c → α} {e:¬c → α} (h:c):=@dif_pos c inst h α t e
private abbrev _CA {α β} {a₁ a₂:α} (f:α → β) (h:a₁=a₂):=@congrArg α β a₁ a₂ f h
open OMA.S_arxiv_1908_11300
lemma _d2 (b:List ℕ) :
  Fintype.card (Vert b)=b.sum:=by
 simp[Vert,Fintype.card_sigma,Fin.sum_univ_def]
def _CG (b:List ℕ):Prop :=
 ∃ f:Vert b ≃ Fin b.sum,
  _IJ fun v=>((f (next v):ℕ):ℤ)-(f v:ℕ)
lemma _a7 (e:List ℕ):_CG e ↔ HasGDL e:=by
 have g:Fintype.card (Vert e)=e.sum:=_d2 e;constructor
 . rintro ⟨f,hf⟩
   refine ⟨f.trans (finCongr g.symm),?_⟩;intro c b h;apply hf;simpa[finCongr] using h
 . rintro ⟨f,hf⟩
   refine ⟨f.trans (finCongr g),?_⟩;intro c b h;apply hf;simpa[finCongr] using h
lemma _f9 {o n:List ℕ} (hp:o.Perm n) :
  ∃ e:Vert o ≃ Vert n,∀ v,e (next v)=next (e v):=by
 induction hp with
 | nil=>exact ⟨Equiv.refl _,fun _=>rfl⟩
 | @cons x l₁ l₂ _ ih =>
  rcases ih with ⟨e,z⟩
  let c:Vert (x::l₁)->Vert (x::l₂):=fun ⟨i,j⟩ =>
    Fin.cases (motive:=fun i=>Fin (x::l₁)[i]->Vert (x::l₂))
     (fun j=>⟨⟨0,by simp⟩,j⟩)
     (fun i' j=>let p:=e ⟨i',j⟩;⟨p.1.succ,p.2⟩) i j
  let f:Vert (x::l₂)->Vert (x::l₁):=fun ⟨i,j⟩ =>
    Fin.cases (motive:=fun i=>Fin (x::l₂)[i]->Vert (x::l₁))
     (fun j=>⟨⟨0,by simp⟩,j⟩)
     (fun i' j=>let p:=e.symm ⟨i',j⟩;⟨p.1.succ,p.2⟩) i j
  refine ⟨{
    toFun:=c
    invFun:=f
    left_inv:=by
     rintro ⟨i,j⟩
     refine Fin.cases (motive:=fun i=>∀ j,f (c ⟨i,j⟩)=⟨i,j⟩) ?_ ?_ i j
     . intro j;rfl
     . intro i' j;simp only[c,f,Fin.cases_succ];have t:(⟨(e ⟨i',j⟩).1,(e ⟨i',j⟩).2⟩:Vert l₂)=e ⟨i',j⟩:=rfl;rw[t,Equiv.symm_apply_apply]
    right_inv:=by
     rintro ⟨i,j⟩
     refine Fin.cases (motive:=fun i=>∀ j,c (f ⟨i,j⟩)=⟨i,j⟩) ?_ ?_ i j
     . intro j;rfl
     . intro i' j;simp only[c,f,Fin.cases_succ];have t:(⟨(e.symm ⟨i',j⟩).1,(e.symm ⟨i',j⟩).2⟩:Vert l₁)=e.symm ⟨i',j⟩:=rfl;rw[t,Equiv.apply_symm_apply]
  },?_⟩
  rintro ⟨i,j⟩
  refine Fin.cases (motive:=fun i=>∀ j,c (next ⟨i,j⟩)=next (c ⟨i,j⟩)) ?_ ?_ i j
  . intro j;rfl
  . intro i' j;have t:=z ⟨i',j⟩;simp only[c,next,Fin.cases_succ] at t ⊢;exact _CA (fun p:Vert l₂=>(⟨p.1.succ,p.2⟩:Vert (x::l₂))) t
 | @swap x y l =>
  let c:Vert (y::x::l)->Vert (x::y::l):=fun ⟨i,j⟩ =>
    Fin.cases (motive:=fun i=>Fin (y::x::l)[i]->Vert (x::y::l))
     (fun j=>⟨⟨1,by simp⟩,j⟩)
     (fun b=>Fin.cases (motive:=fun b=>Fin (y::x::l)[b.succ]->Vert (x::y::l))
       (fun j=>⟨⟨0,by simp⟩,j⟩)
       (fun g j=>⟨g.succ.succ,j⟩) b) i j
  let f:Vert (x::y::l)->Vert (y::x::l):=fun ⟨i,j⟩ =>
    Fin.cases (motive:=fun i=>Fin (x::y::l)[i]->Vert (y::x::l))
     (fun j=>⟨⟨1,by simp⟩,j⟩)
     (fun b=>Fin.cases (motive:=fun b=>Fin (x::y::l)[b.succ]->Vert (y::x::l))
       (fun j=>⟨⟨0,by simp⟩,j⟩)
       (fun g j=>⟨g.succ.succ,j⟩) b) i j
  refine ⟨{
    toFun:=c
    invFun:=f
    left_inv:=by
     rintro ⟨i,j⟩
     refine Fin.cases (motive:=fun i=>∀ j,f (c ⟨i,j⟩)=⟨i,j⟩)
       (fun _=>rfl)
       (fun b=>Fin.cases (motive:=fun b=>∀ j,f (c ⟨b.succ,j⟩)=⟨b.succ,j⟩)
        (fun _=>rfl) (fun _ _=>rfl) b) i j
    right_inv:=by
     rintro ⟨i,j⟩
     refine Fin.cases (motive:=fun i=>∀ j,c (f ⟨i,j⟩)=⟨i,j⟩)
       (fun _=>rfl)
       (fun b=>Fin.cases (motive:=fun b=>∀ j,c (f ⟨b.succ,j⟩)=⟨b.succ,j⟩)
        (fun _=>rfl) (fun _ _=>rfl) b) i j
  },?_⟩
  rintro ⟨i,j⟩
  refine Fin.cases (motive:=fun i=>∀ j,c (next ⟨i,j⟩)=next (c ⟨i,j⟩))
    (fun _=>rfl)
    (fun b=>Fin.cases (motive:=fun b=>∀ j,c (next ⟨b.succ,j⟩)=next (c ⟨b.succ,j⟩))
     (fun _=>rfl) (fun _ _=>rfl) b) i j
 | trans _ _ ih₁ ih₂ =>
  rcases ih₁ with ⟨u,q⟩;rcases ih₂ with ⟨w,r⟩;exact ⟨u.trans w,fun v=>by simp[q,r]⟩
lemma _e4 {c b:List ℕ} (o:c.Perm b) :
  _CG c->_CG b:=by
 rintro ⟨f,hf⟩
 rcases _f9 o with ⟨e,q⟩;have hs:c.sum=b.sum:=o.sum_eq;refine ⟨e.symm.trans (f.trans (finCongr hs)),?_⟩;intro g l h
 have r:∀ v,e.symm (next v)=next (e.symm v):=by
  intro v;apply e.injective;simp[q]
 have n:((f (next (e.symm g)):ℕ):ℤ)-(f (e.symm g):ℕ) =
   ((f (next (e.symm l)):ℕ):ℤ)-(f (e.symm l):ℕ):=by
  simpa[r,finCongr] using h
 exact e.symm.injective (hf n)
def _SU (c b:List ℕ):Prop :=
 ∃ (h2:∀ i:Fin b.length,2<=b[i])
  (f:Vert (c++b) ≃ Fin (c++b).sum),
  _IJ (fun v=>((f (next v):ℕ):ℤ)-(f v:ℕ)) ∧
  ∀ i:Fin b.length,
   let e:Fin (c++b).length:=⟨c.length+i.1,by simp⟩
   have hgt:2<=(c++b)[e]:=by
    simpa[e,_GR] using h2 i
   (f ⟨e,⟨0,by omega⟩⟩:ℕ)=i.1 ∧
   (f ⟨e,⟨1,by omega⟩⟩:ℕ)=(c++b).sum-2 - i.1
lemma _f2 (n:ℕ) (x:Fin n) :
   (finRotate n x:ℕ)=if x.1+1 < n then x.1+1 else 0:=by
 rcases n with _ | m
 . exact Fin.elim0 x
 . by_cases h:x.1+1 < m+1
   . rw[_IP h];simp only[finRotate_apply,Fin.val_add,Fin.val_one'];rcases m with _ | m'
     . omega
     . rw[Nat.mod_eq_of_lt (by omega:1 < m'+2),Nat.mod_eq_of_lt h]
   . rw[_IN h];have b:x=Fin.last m:=(by ext;simp[Fin.last];omega);subst b;simp[finRotate_apply]
lemma getElem_cons_zero_of_eq {α:Type*} (a:α) (l:List α) (i:ℕ)
  (hi:i < (a::l).length) (b:i=0):(a::l)[i]'hi=a:=by
 subst b;rfl
lemma getElem_cons_succ_of_ne {α:Type*} (a:α) (l:List α) (i:ℕ)
  (hi:i < (a::l).length) (h0:i≠0) :
  (a::l)[i]'hi=l[i-1]'(by simp at hi;omega):=by
 cases i with
 | zero=>omega
 | succ n=>rfl
lemma getElem_cons2_of_ge2 {α:Type*} (a b:α) (l:List α) (i:ℕ)
  (hi:i < (a::b::l).length) (h0:i≠0) (h1:i≠1) :
  (a::b::l)[i]'hi=l[i-2]'(by simp at hi;omega):=by
 cases i with
 | zero=>omega
 | succ n =>
  cases n with
  | zero=>omega
  | succ m=>rfl
lemma getElem_cons2_of_eq1 {α:Type*} (a b:α) (l:List α) (i:ℕ)
  (hi:i < (a::b::l).length) (c:i=1) :
  (a::b::l)[i]'hi=b:=by
 subst c;rfl
lemma _d9 {f:List ℕ} {a b:Vert f} (e:a.1.1=b.1.1) (c:a.2.1=b.2.1) :
  a=b:=by
 rcases a with ⟨⟨c₁,hc₁⟩,⟨p₁,hp₁⟩⟩;rcases b with ⟨⟨c₂,hc₂⟩,⟨p₂,hp₂⟩⟩;dsimp only at e c;subst e;subst c;rfl
lemma _e7 (N:ℕ) (c b g:List ℕ)
  (o:g.sum<=N) (n:g.length=b.length) (r:g.Pairwise (·>=·))
  (u:_SU c b) :
  _CG (c++List.zipWith (fun a e=>a+2*e) b g):=by
 rcases u with ⟨t,f,l,q⟩
 exact (_a7 _).mpr
  (OMA.R_arxiv_1908_11300_R2.theorem_u_lengthen_gdl N c b g o n r t f l q)
lemma hasCycleGDL_nil:_CG []:=by
 let f:Vert [] ≃ Fin ([]:List ℕ).sum :=
  { toFun:=fun v=>Fin.elim0 v.1
    invFun:=fun i=>Fin.elim0 i
    left_inv:=fun v=>Fin.elim0 v.1
    right_inv:=fun i=>Fin.elim0 i }
 exact ⟨f,fun v=>Fin.elim0 v.1⟩
def _a0 (x:ℕ):List ℕ->List ℕ
 | []=>[x]
 | y::ys=>if y<=x then x::y::ys else y::_a0 x ys
def _c8:List ℕ->List ℕ
 | []=>[]
 | x::xs=>_a0 x (_c8 xs)
lemma _b5 (x:ℕ) (l:List ℕ):(_a0 x l).Perm (x::l):=by
 induction l with
 | nil=>simp[_a0]
 | cons y ys ih =>
  simp only[_a0];split_ifs
  . exact List.Perm.refl _
  . exact (ih.cons y).trans (List.Perm.swap x y ys)
lemma _g8 (l:List ℕ):(_c8 l).Perm l:=by
 induction l with
 | nil=>simp[_c8]
 | cons x xs ih=>exact (_b5 x (_c8 xs)).trans (ih.cons x)
lemma _e5 (x:ℕ) {l:List ℕ} (c:l.Pairwise (·>=·)) :
  (_a0 x l).Pairwise (·>=·):=by
 induction l with
 | nil=>simp[_a0]
 | cons y ys ih =>
  simp only[_a0];rw[List.pairwise_cons] at c;split_ifs with h
  . rw[List.pairwise_cons];refine ⟨?_,List.pairwise_cons.mpr c⟩;intro z b;rcases List.mem_cons.mp b with rfl | b'
    . exact h
    . exact le_trans (c.1 z b') h
  . rw[List.pairwise_cons];refine ⟨?_,ih c.2⟩;intro z b;have b':z ∈ x::ys:=(_b5 x ys).subset b;rcases List.mem_cons.mp b' with rfl | e
    . omega
    . exact c.1 z e
lemma _f1 (l:List ℕ):(_c8 l).Pairwise (·>=·):=by
 induction l with
 | nil=>simp[_c8]
 | cons x xs ih=>exact _e5 x ih
lemma _g0 (c:List ℕ) (b:∀ k ∈ c,5<=k∧k%2=1) :
  List.zipWith (fun a e=>a+2*e) (List.replicate c.length 5) (c.map (fun k=>(k-5)/2))=c:=by
 induction c with
 | nil=>simp
 | cons a tl ih =>
  have ha:=b a List.mem_cons_self;have f:∀ k ∈ tl,5<=k∧k%2=1:=fun k g=>b k (List.mem_cons_of_mem a g);simp only[List.length_cons,List.replicate_succ,List.map_cons,List.zipWith_cons_cons];congr 1
  . omega
  . exact ih f
lemma _g5 {e c:List ℕ}
  (n:∀ k ∈ c,5<=k∧k%2=1)
  (v:_SU e (List.replicate c.length 5)) :
  _CG (e++c):=by
 let l:=_c8 c;have f:l.Perm c:=_g8 c;have o:l.length=c.length:=f.length_eq;have g:∀ k ∈ l,5<=k∧k%2=1:=fun k w=>n k (f.subset w);let r:=l.map (fun k=>(k-5)/2)
 have t:r.Pairwise (·>=·):=by
  have q:l.Pairwise (·>=·):=_f1 c;rw[List.pairwise_map];exact q.imp (fun {a b} hab=>by omega)
 have v':_SU e (List.replicate l.length 5):=(by rwa[o])
 have u:=_e7 r.sum e (List.replicate l.length 5) r
  (le_refl _) (by simp[r]) t v'
 rw[_g0 l g] at u;exact _e4 (List.Perm.append_left e f) u
structure _AP2 where
 lo :ℕ
 hi :ℕ
 sl :ℤ
 off:ℤ
def _AP2.f24 (p:_AP2):ℤ :=
 if 0<=p.sl then p.sl*(p.lo:ℤ)+p.off else p.sl*((p.hi:ℤ)-1)+p.off
def _AP2.f25 (p:_AP2):ℤ :=
 if 0<=p.sl then p.sl*((p.hi:ℤ)-1)+p.off else p.sl*(p.lo:ℤ)+p.off
def _AP2.mem (p:_AP2) (d:ℤ):Prop :=
 ∃ j:ℕ,p.lo<=j∧j < p.hi∧d=p.sl*(j:ℤ)+p.off
def _AP2.f23 (p q:_AP2):Prop :=
 (p.f25 < q.f24) ∨
 (q.f25 < p.f24) ∨
 (2 ∣ p.sl∧2 ∣ q.sl∧p.off%2≠q.off%2) ∨
 (3 ∣ p.sl∧3 ∣ q.sl∧p.off%3≠q.off%3)
def _AP2.f34 (p:_AP2) (h:ℕ):Prop :=
 ((h:ℤ)<=p.f24∧1<=p.f24)∨(p.f25<=-(h:ℤ)∧p.f25<=-1)
def _AP2.f22 (p:_AP2):Prop :=
 p.sl≠0∨p.hi<=p.lo+1
lemma _AP2.bounds_of_mem {p:_AP2} {d:ℤ} (h:p.mem d) :
   p.f24<=d∧d<=p.f25:=by
 rcases h with ⟨j,hlo,hhi,rfl⟩;simp only[_AP2.f24,_AP2.f25];split_ifs with hsl
 . constructor<;>nlinarith
 . constructor<;>nlinarith
lemma _AP2.disjoint_of_separated {p q:_AP2} (f:p.f23 q)
   {d:ℤ} (r:p.mem d) (l:q.mem d):False:=by
 have hb1:=p.bounds_of_mem r;have hb2:=q.bounds_of_mem l;rcases f with hlt | hgt | ⟨⟨a,n⟩,⟨b,u⟩,g⟩ | ⟨⟨a,n⟩,⟨b,u⟩,g⟩
 . omega
 . omega
 . rcases r with ⟨j1,_,_,e⟩;rcases l with ⟨j2,_,_,c⟩;rw[n] at e;rw[u] at c;have t:(2*a*(j1:ℤ))%2=0:=(by rw[mul_assoc];exact Int.mul_emod_right 2 _);have o:(2*b*(j2:ℤ))%2=0:=(by rw[mul_assoc];exact Int.mul_emod_right 2 _);omega
 . rcases r with ⟨j1,_,_,e⟩;rcases l with ⟨j2,_,_,c⟩;rw[n] at e;rw[u] at c;have t:(3*a*(j1:ℤ))%3=0:=(by rw[mul_assoc];exact Int.mul_emod_right 3 _);have o:(3*b*(j2:ℤ))%3=0:=(by rw[mul_assoc];exact Int.mul_emod_right 3 _);omega
lemma _AP2.abs_ge_of_absGe {p:_AP2} {h:ℕ} (c:p.f34 h)
   {d:ℤ} (f:p.mem d):(h:ℤ)<=|d|∧d≠0:=by
 have hb:=p.bounds_of_mem f;rcases c with ⟨e,b⟩ | ⟨e,b⟩
 . constructor
   . rw[abs_of_nonneg (by omega)];omega
   . omega
 . constructor
   . rw[abs_of_neg (by omega)];omega
   . omega
lemma _AP2.index_eq_of_eval_eq {p:_AP2} (b:p.f22)
   {j1 j2:ℕ} (h1lo:p.lo<=j1) (h1hi:j1 < p.hi)
   (h2lo:p.lo<=j2) (h2hi:j2 < p.hi)
   (heq:p.sl*(j1:ℤ)+p.off=p.sl*(j2:ℤ)+p.off):j1=j2:=by
 rcases b with c | hsing
 . have:p.sl*(j1:ℤ)=p.sl*(j2:ℤ):=by omega
   have hjeq:(j1:ℤ)=(j2:ℤ):=mul_left_cancel₀ c this;omega
 . omega
def _b7 (p j:ℕ):ℕ :=
 let h:=p/2
 if j < h then 2*j+1 else 2*(j-h)
lemma _h7 {p j:ℕ} (hj:j < p):_b7 p j < p:=by
 simp only[_b7];split_ifs<;>omega
lemma _h4 {p j1 j2:ℕ}
  (b:_b7 p j1=_b7 p j2):j1=j2:=by
 simp only[_b7] at b;split_ifs at b<;>omega
def _j (p j:ℕ):ℕ :=
 let m:=p/2;let c:=m/2+1
 if j < c then 2*j+(m-1)
 else if j < m then 2*j-(m+1)
 else if j < p-c then 2*j+2-m
 else 2*j+2-3*m
lemma _b0 {p j:ℕ} (_hp:8<=p) (hmod:p%6=2) (hj:j < p) :
  _j p j < p:=by
 simp only[_j];split_ifs<;>omega
lemma _d8 {p j1 j2:ℕ} (hp:8<=p) (hmod:p%6=2)
  (h1:j1 < p) (h2:j2 < p) (b:_j p j1=_j p j2):j1=j2:=by
 let m:=p/2;let c:=m/2+1;have hm2:p=2*m:=(by omega);have hcm:m+1<=2*c:=(by omega);have hpc:3*m<=2*(p-c)+2:=(by omega)
 have b':(if j1 < c then 2*j1+(m-1)
    else if j1 < m then 2*j1-(m+1)
    else if j1 < p-c then 2*j1+2-m
    else 2*j1+2-3*m) =
   (if j2 < c then 2*j2+(m-1)
    else if j2 < m then 2*j2-(m+1)
    else if j2 < p-c then 2*j2+2-m
    else 2*j2+2-3*m):=b
 split_ifs at b'<;>omega
def _v (p j:ℕ):ℕ :=
 if j < p-1 then _j (p-1) j else p-1
lemma _h1 {p j:ℕ} (hp:9<=p) (hmod:p%6=3) (hj:j < p) :
   _v p j < p:=by
 simp only[_v];split_ifs with h
 . have:=_b0 (p:=p-1) (by omega) (by omega) h;omega
 . omega
lemma _g4 {p j1 j2:ℕ} (hp:9<=p) (hmod:p%6=3)
   (h1:j1 < p) (h2:j2 < p) (b:_v p j1=_v p j2):j1=j2:=by
 simp only[_v] at b
 by_cases c:j1 < p-1<;>by_cases e:j2 < p-1
 . rw[_IP c,_IP e] at b;exact _d8 (p:=p-1) (by omega) (by omega) c e b
 . rw[_IP c,_IN e] at b
   have:=_b0 (p:=p-1) (by omega) (by omega) c;omega
 . rw[_IN c,_IP e] at b
   have:=_b0 (p:=p-1) (by omega) (by omega) e;omega
 . omega
def _b (p j:ℕ):ℕ :=
 if p%6=2 then _j p j
 else if p%6=3 then _v p j
 else _b7 p j
lemma _h {p j:ℕ} (b:p%6=2->8<=p)
   (c:p%6=3->9<=p) (e:j < p):_b p j < p:=by
 simp only[_b];split_ifs with f h3
 . exact _b0 (b f) f e
 . exact _h1 (c h3) h3 e
 . exact _h7 e
lemma _u {p j1 j2:ℕ} (e:p%6=2->8<=p)
   (f:p%6=3->9<=p) (l:j1 < p) (g:j2 < p)
   (b:_b p j1=_b p j2):j1=j2:=by
 simp only[_b] at b;split_ifs at b with c h3m
 . exact _d8 (e c) c l g b
 . exact _g4 (f h3m) h3m l g b
 . exact _h4 b
def _m (p:ℕ) (s:Fin 4) (j:ℕ):ℕ :=
 match s.1 with
 | 0=>_b p j
 | 1=>p-1 - _b p j
 | 2=>_b p (p-1 - j)
 | _=>p-1 - _b p (p-1 - j)
lemma _b9 {p j:ℕ} (s:Fin 4) (c:p%6=2->8<=p)
  (f:p%6=3->9<=p) (l:j < p):_m p s j < p:=by
 have e:=_h c f l;have b:=_h c f (j:=p-1 - j) (by omega);rcases s with ⟨g,hsv⟩
 match g with
 | 0=>exact e
 | 1=>simp only[_m];omega
 | 2=>exact b
 | 3=>simp only[_m];omega
 | n+4=>omega
lemma _d0 {p j1 j2:ℕ} (s:Fin 4) (b:p%6=2->8<=p)
  (c:p%6=3->9<=p) (o:j1 < p) (l:j2 < p)
  (e:_m p s j1=_m p s j2):j1=j2:=by
 have g:=_h b c o;have f:=_h b c l;have g':=_h b c (j:=p-1 - j1) (by omega);have f':=_h b c (j:=p-1 - j2) (by omega);rcases s with ⟨q,hsv⟩
 match q with
 | 0=>exact _u b c o l e
 | 1=>simp only[_m] at e;exact _u b c o l (by omega)
 | 2 =>
  simp only[_m] at e
  have:=_u b c (j1:=p-1 - j1) (j2:=p-1 - j2) (by omega) (by omega) e
  omega
 | 3 =>
  simp only[_m] at e
  have:=_u b c (j1:=p-1 - j1) (j2:=p-1 - j2) (by omega) (by omega) (by omega)
  omega
 | n+4=>omega
def _c9 (p:ℕ) (md:Fin 3) (s:Fin 4) (j:ℕ):ℕ :=
 match md.1 with
 | 0=>j
 | 1=>p-1 - j
 | _=>_m p s j
lemma _i1 {p j:ℕ} (md:Fin 3) (s:Fin 4) (b:p%6=2->8<=p)
  (c:p%6=3->9<=p) (e:j < p):_c9 p md s j < p:=by
 rcases md with ⟨f,hmv⟩
 match f with
 | 0=>exact e
 | 1=>simp only[_c9];omega
 | 2=>exact _b9 s b c e
 | n+3=>omega
lemma _h8 {p j1 j2:ℕ} (md:Fin 3) (s:Fin 4) (e:p%6=2->8<=p)
  (c:p%6=3->9<=p) (l:j1 < p) (f:j2 < p)
  (b:_c9 p md s j1=_c9 p md s j2):j1=j2:=by
 rcases md with ⟨g,hmv⟩
 match g with
 | 0=>exact b
 | 1=>simp only[_c9] at b;omega
 | 2=>exact _d0 s e c l f b
 | n+3=>omega
def _f (p L Mm1:ℕ) (isLast f19:Bool) (md:Fin 3) (s:Fin 4) (j:ℕ):ℕ :=
 if !isLast then L+_c9 p md s j
 else match md.1 with
 | 2 =>
  let v:=_m p s j
  if v=p-1 then Mm1 else L+v
 | 0 =>
  if f19 then (if j=p-1 then Mm1 else L+j)
  else (if j=0 then Mm1 else L+(j-1))
 | _ =>
  if f19 then (if j=p-1 then Mm1 else L+(p-2 - j))
  else (if j=0 then Mm1 else L+(p-1 - j))
lemma _f7 {p L Mm1 j:ℕ} {isLast f19:Bool} {md:Fin 3} {s:Fin 4}
  (b:p%6=2->8<=p) (c:p%6=3->9<=p) (f:j < p) :
  (isLast=false∧L<=_f p L Mm1 isLast f19 md s j∧_f p L Mm1 isLast f19 md s j < L+p) ∨
  (isLast=true∧((L<=_f p L Mm1 isLast f19 md s j∧_f p L Mm1 isLast f19 md s j < L+p-1) ∨
    _f p L Mm1 isLast f19 md s j=Mm1)):=by
 cases isLast with
 | false =>
  left;have e:=_i1 md s b c f;simp only[_f,Bool.not_false,↓reduceIte];exact ⟨trivial,by omega,by omega⟩
 | true =>
  right;refine ⟨rfl,?_⟩;rcases md with ⟨g,hmv⟩
  match g with
  | 0 =>
   simp only[_f,_N,_F,↓reduceIte]
   cases f19<;>split_ifs<;>omega
  | 1 =>
   simp only[_f,_N,_F,↓reduceIte]
   cases f19<;>split_ifs<;>omega
  | 2 =>
   have e:=_b9 s b c f;simp only[_f,_N,_F,↓reduceIte];split_ifs<;>omega
  | n+3=>omega
lemma _f6 {p L Mm1 j1 j2:ℕ} {isLast f19:Bool} {md:Fin 3} {s:Fin 4}
  (c:p%6=2->8<=p) (e:p%6=3->9<=p)
  (hMm1:L+p-1<=Mm1)
  (g:j1 < p) (f:j2 < p)
  (b:_f p L Mm1 isLast f19 md s j1=_f p L Mm1 isLast f19 md s j2) :
  j1=j2:=by
 cases isLast with
 | false =>
  simp only[_f,Bool.not_false,↓reduceIte] at b;exact _h8 md s c e g f (by omega)
 | true =>
  rcases md with ⟨l,hmv⟩
  match l with
  | 0 =>
   simp only[_f,_N,_F,↓reduceIte] at b
   cases f19<;>split_ifs at b<;>omega
  | 1 =>
   simp only[_f,_N,_F,↓reduceIte] at b
   cases f19<;>split_ifs at b<;>omega
  | 2 =>
   have hlt1:=_b9 s c e g;have hlt2:=_b9 s c e f;simp only[_f,_N,_F,↓reduceIte] at b;split_ifs at b with ha hb
   . exact _d0 s c e g f (by omega)
   . omega
   . omega
   . exact _d0 s c e g f (by omega)
  | n+3=>omega
lemma _i2 {α β γ:Type*} (f:α->β) (c:α->γ) (g:β->γ)
  (b:∀ a,g (f a)=c a)
  (e:∀ a₁ a₂,c a₁=c a₂->f a₁=f a₂->a₁=a₂) :
  _IJ f:=fun a₁ a₂ h =>
 e a₁ a₂ (by rw[<- b a₁,<- b a₂,h]) h
lemma _a5 {α:Type*} {l:List (α × _AP2)}
   (b:(l.map Prod.snd).Pairwise _AP2.f23)
   {i j:Fin l.length} {d:ℤ}
   (hi:(l[i]).2.mem d) (f:(l[j]).2.mem d):i=j:=by
 have b':=List.pairwise_iff_getElem.mp b;by_contra hne;rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with e | c
 . exact _AP2.disjoint_of_separated (by simpa using b' i.1 j.1 (by simp) (by simp) e) hi f
 . exact _AP2.disjoint_of_separated (by simpa using b' j.1 i.1 (by simp) (by simp) c) f hi
structure _A3 where
 c0:ℤ
 c1:ℤ
 c2:ℤ
deriving DecidableEq
def _A3.eval (L:_A3) (k m:ℤ):ℤ:=L.c0+L.c1*k+L.c2*m
def aC (c:ℤ):_A3:=⟨c,0,0⟩
def _s (x y:_A3):_A3:=⟨x.c0+y.c0,x.c1+y.c1,x.c2+y.c2⟩
def _g (x y:_A3):_A3:=⟨x.c0-y.c0,x.c1-y.c1,x.c2-y.c2⟩
def _i3 (x:_A3):_A3:=⟨-x.c0,-x.c1,-x.c2⟩
def aSc (c:ℤ) (x:_A3):_A3:=⟨c*x.c0,c*x.c1,c*x.c2⟩
lemma _A3.f28 (c k m:ℤ):(aC c).eval k m=c:=by simp[_A3.eval,aC]
lemma _A3.f29 (x y:_A3) (k m:ℤ):(_s x y).eval k m=x.eval k m+y.eval k m:=by
 simp only[_A3.eval,_s];ring
lemma _A3.f30 (x y:_A3) (k m:ℤ):(_g x y).eval k m=x.eval k m-y.eval k m:=by
 simp only[_A3.eval,_g];ring
lemma _A3.f31 (x:_A3) (k m:ℤ):(_i3 x).eval k m=-x.eval k m:=by
 simp only[_A3.eval,_i3];ring
lemma _A3.f32 (c:ℤ) (x:_A3) (k m:ℤ):(aSc c x).eval k m=c*x.eval k m:=by
 simp only[_A3.eval,aSc];ring
def _e2 (x:_A3) (b:ℤ):_A3 :=
 ⟨(x.c0-b)/2,x.c1/2,x.c2/2⟩
def _t (x:_A3) (b:ℤ):Bool :=
 decide ((x.c0-b)%2=0)&&decide (x.c1%2=0)&&decide (x.c2%2=0)
lemma _A3.f33 {x:_A3} {b k m:ℤ} (e:_t x b=true) :
  2*(_e2 x b).eval k m+b=x.eval k m:=by
 simp only[_t,_A,_D] at e;rcases e with ⟨⟨g,f⟩,c⟩;have g':2*((x.c0-b)/2)+b=x.c0:=(by omega);have f':2*(x.c1/2)=x.c1:=(by omega);have c':2*(x.c2/2)=x.c2:=(by omega);have h1k:2*(x.c1/2*k)=x.c1*k:=(by rw[<- mul_assoc,f']);have h2m:2*(x.c2/2*m)=x.c2*m:=(by rw[<- mul_assoc,c']);simp only[_A3.eval,_e2];linarith
def _a (L:_A3) (b f37 f38 f39 f40 f41 f42 f43:ℤ):Bool :=
 if L.c2==0 then
  if L.c1==0 then decide (b<=L.c0)
  else decide (0<=L.c1)&&decide (b<=L.c0+f37*L.c1)
 else
  let c0:=L.c0-b
  if 0<=L.c2 then
   let sl:=L.c1*f39+L.c2*f38;decide (0<=sl)&&decide (0<=c0*f39+L.c2*f40+f37*sl)
  else
   let sl:=L.c1*f42+L.c2*f41;decide (0<=sl)&&decide (0<=c0*f42+L.c2*f43+f37*sl)
lemma _c {L:_A3} {b f37 f38 f39 f40 f41 f42 f43 k m:ℤ}
   (hqlo:0 < f39) (hqhi:0 < f42)
   (t:f37<=k) (v:f38*k+f40<=f39*m) (q:f42*m<=f41*k+f43)
   (e:_a L b f37 f38 f39 f40 f41 f42 f43=true) :
   b<=L.eval k m:=by
 simp only[_a] at e;split_ifs at e with g hc10 hc2
 . have o:L.c2=0:=_BE.mp g;have r:L.c1=0:=_BE.mp hc10;simp only[_A3.eval,r,o,zero_mul,add_zero];exact _U e
 . have o:L.c2=0:=_BE.mp g;simp only[_A,_D] at e;have f:f37*L.c1<=k*L.c1:=Int.mul_le_mul_of_nonneg_right t e.1;simp only[_A3.eval,o,zero_mul,add_zero];linarith [e.2]
 . simp only[_A,_D] at e;rcases e with ⟨l,w⟩
   have r:0<=(L.eval k m-b)*f39:=by
    have f:L.c2*(f38*k+f40)<=L.c2*(f39*m) :=
     Int.mul_le_mul_of_nonneg_left v hc2
    have n:f37*(L.c1*f39+L.c2*f38)<=k*(L.c1*f39+L.c2*f38) :=
     Int.mul_le_mul_of_nonneg_right t l
    have u:(L.eval k m-b)*f39 =
      (L.c0-b)*f39+k*(L.c1*f39+L.c2*f38)+(L.c2*(f39*m)-L.c2*(f38*k)):=by
     simp only[_A3.eval];ring
    linarith
   nlinarith
 . simp only[_A,_D] at e;rcases e with ⟨l,w⟩;have c:0<=-L.c2:=(by omega)
   have r:0<=(L.eval k m-b)*f42:=by
    have f:(-L.c2)*(f42*m)<=(-L.c2)*(f41*k+f43) :=
     Int.mul_le_mul_of_nonneg_left q c
    have n:f37*(L.c1*f42+L.c2*f41)<=k*(L.c1*f42+L.c2*f41) :=
     Int.mul_le_mul_of_nonneg_right t l
    have u:(L.eval k m-b)*f42 =
      (L.c0-b)*f42+k*(L.c1*f42+L.c2*f41)+((-L.c2)*(f41*k)-(-L.c2)*(f42*m)):=by
     simp only[_A3.eval];ring
    linarith
   nlinarith
def _d (A B:_A3) (b f37 f38 f39 f40 f41 f42 f43:ℤ):Bool :=
 let c2:=A.c2-B.c2
 if c2==0 then
  let c1:=A.c1-B.c1
  if c1==0 then decide (b<=A.c0-B.c0)
  else decide (0<=c1)&&decide (b<=A.c0-B.c0+f37*c1)
 else
  let c0:=A.c0-B.c0-b
  if 0<=c2 then
   let sl:=(A.c1-B.c1)*f39+c2*f38;decide (0<=sl)&&decide (0<=c0*f39+c2*f40+f37*sl)
  else
   let sl:=(A.c1-B.c1)*f42+c2*f41;decide (0<=sl)&&decide (0<=c0*f42+c2*f43+f37*sl)
lemma _n {A B:_A3} {b f37 f38 f39 f40 f41 f42 f43 k m:ℤ}
  (e:0 < f39) (c:0 < f42)
  (l:f37<=k) (g:f38*k+f40<=f39*m) (f:f42*m<=f41*k+f43)
  (n:_d A B b f37 f38 f39 f40 f41 f42 f43=true) :
  b<=A.eval k m-B.eval k m:=by
 have h:=_c e c l g f (L:=_g A B) n;rwa[_A3.f30] at h
def _l (L:_A3) (b f37 f38 f39 f40 f41 f42 f43:ℤ):Bool :=
 _a (_i3 L) (-b) f37 f38 f39 f40 f41 f42 f43
lemma _k {L:_A3} {b f37 f38 f39 f40 f41 f42 f43 k m:ℤ}
  (e:0 < f39) (c:0 < f42)
  (l:f37<=k) (g:f38*k+f40<=f39*m) (f:f42*m<=f41*k+f43)
  (n:_l L b f37 f38 f39 f40 f41 f42 f43=true) :
  L.eval k m<=b:=by
 have h:=_c e c l g f n;rw[_A3.f31] at h;omega
structure _SP where
 lo:_A3
 hi:_A3
 sl:ℤ
 off:_A3
deriving DecidableEq
def _SP.f35 (sp:_SP) (k m:ℤ):_AP2 :=
 ⟨(sp.lo.eval k m).toNat,(sp.hi.eval k m).toNat,sp.sl,sp.off.eval k m⟩
def _SP.f20 (sp:_SP):_A3 :=
 if 0<=sp.sl then _s (aSc sp.sl sp.lo) sp.off
 else _s (aSc sp.sl (_g sp.hi (aC 1))) sp.off
def _SP.f21 (sp:_SP):_A3 :=
 if 0<=sp.sl then _s (aSc sp.sl (_g sp.hi (aC 1))) sp.off
 else _s (aSc sp.sl sp.lo) sp.off
lemma _SP.toAP_min_max {sp:_SP} {k m:ℤ}
  (b:0<=sp.lo.eval k m) (hdiff:1<=sp.hi.eval k m-sp.lo.eval k m) :
  (sp.f35 k m).f24=sp.f20.eval k m ∧
  (sp.f35 k m).f25=sp.f21.eval k m:=by
 have c:((sp.lo.eval k m).toNat:ℤ)=sp.lo.eval k m:=_TN b;have f:0<=sp.hi.eval k m:=(by omega);have e:((sp.hi.eval k m).toNat:ℤ)=sp.hi.eval k m:=_TN f;simp only[_SP.f35,_AP2.f24,_AP2.f25,_SP.f20,_SP.f21,c,e]
 split_ifs with hsl <;>
  simp only[_A3.f29,_A3.f32,_A3.f30,_A3.f28,and_self]
def _SP.f0 (sp:_SP):_SP :=
 if sp.f20==sp.f21 then ⟨sp.lo,sp.hi,0,sp.f20⟩ else sp
lemma _SP.normSingleton_eval {sp:_SP} {k m:ℤ} {j:ℕ}
   (c:0<=sp.lo.eval k m) (o:1<=sp.hi.eval k m-sp.lo.eval k m)
   (hlo:(sp.lo.eval k m).toNat<=j) (hhi:j < (sp.hi.eval k m).toNat) :
   sp.sl*(j:ℤ)+sp.off.eval k m =
    sp.f0.sl*(j:ℤ)+sp.f0.off.eval k m ∧
   sp.f0.lo=sp.lo∧sp.f0.hi=sp.hi:=by
 simp only[_SP.f0];split_ifs with n
 . have n':sp.f20=sp.f21:=_BE.mp n;have l:=_SP.toAP_min_max c o;have f:((sp.lo.eval k m).toNat:ℤ)=sp.lo.eval k m:=_TN c;have g:((sp.hi.eval k m).toNat:ℤ)=sp.hi.eval k m:=_TN (by omega);have hj_ge:sp.lo.eval k m<=(j:ℤ):=(by omega);have hj_le:(j:ℤ)<=sp.hi.eval k m-1:=(by omega);have e:(sp.f35 k m).f24=(sp.f35 k m).f25:=(by rw[l.1,l.2,n']);simp only[_SP.f35,_AP2.f24,_AP2.f25,f,g] at e
   have q:sp.sl*(j:ℤ)+sp.off.eval k m=(sp.f35 k m).f24:=by
    simp only[_SP.f35,_AP2.f24,f,g];split_ifs at e ⊢ with hsl
    . by_cases t:sp.sl=0
      . rw[t];simp
      . have u:sp.lo.eval k m=sp.hi.eval k m-1:=by
         have r:sp.sl*(sp.lo.eval k m-(sp.hi.eval k m-1))=0:=(by linarith);rcases mul_eq_zero.mp r with h | h<;>omega
        have b:(j:ℤ)=sp.lo.eval k m:=(by omega);rw[b]
    . have u:sp.lo.eval k m=sp.hi.eval k m-1:=by
        have r:sp.sl*(sp.lo.eval k m-(sp.hi.eval k m-1))=0:=(by linarith);rcases mul_eq_zero.mp r with h | h<;>omega
      have b:(j:ℤ)=sp.hi.eval k m-1:=(by omega);rw[b]
   refine ⟨?_,rfl,rfl⟩;simp only[zero_mul,zero_add];rw[q,l.1]
 . exact ⟨rfl,rfl,rfl⟩
def _c2 (sp:_SP) (f15:_A3) (f37 f38 f39 f40 f41 f42 f43:ℤ):Bool :=
 let b:=sp.f0;let mn:=b.f20;let mx:=b.f21
 _a sp.lo 0 f37 f38 f39 f40 f41 f42 f43 &&
 _a (_g sp.hi sp.lo) 1 f37 f38 f39 f40 f41 f42 f43 &&
 (decide (b.sl≠0)||_l (_g sp.hi sp.lo) 1 f37 f38 f39 f40 f41 f42 f43) &&
 ((_a (_g mn f15) 0 f37 f38 f39 f40 f41 f42 f43 &&
   _a mn 1 f37 f38 f39 f40 f41 f42 f43) ||
  (_l (_s mx f15) 0 f37 f38 f39 f40 f41 f42 f43 &&
   _l mx (-1) f37 f38 f39 f40 f41 f42 f43))
structure _e where
 sl:ℤ
 off:_A3
 mn:_A3
 mx:_A3
def _a9 (sp:_SP):_e :=
 let p:=sp.f0
 ⟨p.sl,p.off,p.f20,p.f21⟩
def _o (c b:_e) (f37 f38 f39 f40 f41 f42 f43:ℤ):Bool :=
 _d c.mn b.mx 1 f37 f38 f39 f40 f41 f42 f43 ||
 (decide (c.sl%2=0)&&decide (b.sl%2=0) &&
  decide ((c.off.c1-b.off.c1)%2=0)&&decide ((c.off.c2-b.off.c2)%2=0) &&
  decide ((c.off.c0-b.off.c0)%2≠0)) ||
 (decide (c.sl%3=0)&&decide (b.sl%3=0) &&
  decide ((c.off.c1-b.off.c1)%3=0)&&decide ((c.off.c2-b.off.c2)%3=0) &&
  decide ((c.off.c0-b.off.c0)%3≠0))
def _a4 (c b:_e) (f37 f38 f39 f40 f41 f42 f43:ℤ):Bool :=
 _d b.mn c.mx 1 f37 f38 f39 f40 f41 f42 f43 ||
 _o c b f37 f38 f39 f40 f41 f42 f43
def _y (b c:_SP) (f37 f38 f39 f40 f41 f42 f43:ℤ):Bool :=
 _a4 (_a9 b) (_a9 c) f37 f38 f39 f40 f41 f42 f43
def _r (b:List _e) (f37 f38 f39 f40 f41 f42 f43:ℤ):Bool :=
 match b with
 | []=>true
 | p::rest =>
  rest.all (fun q=>_a4 p q f37 f38 f39 f40 f41 f42 f43) &&
  _r rest f37 f38 f39 f40 f41 f42 f43
def _f5 (x:ℤ × _e):List (ℤ × _e)->List (ℤ × _e)
 | []=>[x]
 | y::ys=>if decide (x.1<=y.1) then x::y::ys else y::_f5 x ys
def _g9:List (ℤ × _e)->List (ℤ × _e)
 | []=>[]
 | x::xs=>_f5 x (_g9 xs)
def _h9 (e b:ℤ) (c:List _e):List _e :=
 (_g9 (c.map fun p=>(p.mn.eval e b,p))).map Prod.snd
def _b8 (f37 f38 f39 f40 f41 f42 f43:ℤ):List _e->Bool
 | []=>true
 | [_]=>true
 | p::q::rest=>_d q.mn p.mn 0 f37 f38 f39 f40 f41 f42 f43&&_b8 f37 f38 f39 f40 f41 f42 f43 (q::rest)
def _f4 (p:_e) (f37 f38 f39 f40 f41 f42 f43:ℤ):List _e->Bool
 | []=>true
 | q::rest =>
  if _d q.mn p.mx 1 f37 f38 f39 f40 f41 f42 f43 then true
  else _o p q f37 f38 f39 f40 f41 f42 f43&&_f4 p f37 f38 f39 f40 f41 f42 f43 rest
def _f3 (f37 f38 f39 f40 f41 f42 f43:ℤ):List _e->Bool
 | []=>true
 | p::rest=>_f4 p f37 f38 f39 f40 f41 f42 f43 rest&&_f3 f37 f38 f39 f40 f41 f42 f43 rest
def _z (b:List _e) (f37 f38 f39 f40 f41 f42 f43:ℤ):Bool :=
 let sp:=_h9 f37 ((f38*f37+f40+f39-1)/f39) b
 if _b8 f37 f38 f39 f40 f41 f42 f43 sp then _f3 f37 f38 f39 f40 f41 f42 f43 sp
 else _r b f37 f38 f39 f40 f41 f42 f43
def _c0 (b:List _SP) (f15:_A3) (f37 f38 f39 f40 f41 f42 f43:ℤ):Bool :=
 b.all (fun p=>_c2 p f15 f37 f38 f39 f40 f41 f42 f43) &&
 _z (b.map _a9) f37 f38 f39 f40 f41 f42 f43
lemma _e0 {sp:_SP} {f15:_A3} {f37 f38 f39 f40 f41 f42 f43 k m:ℤ} {h:ℕ}
   (b:0 < f39) (e:0 < f42)
   (v:f37<=k) (n:f38*k+f40<=f39*m) (l:f42*m<=f41*k+f43)
   (hh:f15.eval k m=(h:ℤ))
   (z:_c2 sp f15 f37 f38 f39 f40 f41 f42 f43=true) :
   0<=sp.lo.eval k m ∧
   1<=sp.hi.eval k m-sp.lo.eval k m ∧
   (sp.f0.f35 k m).f22 ∧
   (sp.f0.f35 k m).f34 h:=by
 simp only[_c2,_A,_O,_D] at z;rcases z with ⟨⟨⟨t,u⟩,q⟩,r⟩;have o:0<=sp.lo.eval k m:=_c b e v n l t
 have f:1<=sp.hi.eval k m-sp.lo.eval k m:=by
   have:=_c b e v n l u
   rwa[_A3.f30] at this
 have c:sp.f0.lo=sp.lo:=by
   simp only[_SP.f0];split_ifs<;>rfl
 have g:sp.f0.hi=sp.hi:=by
   simp only[_SP.f0];split_ifs<;>rfl
 have o':0<=sp.f0.lo.eval k m:=(by rw[c];exact o)
 have f':1<=sp.f0.hi.eval k m-sp.f0.lo.eval k m:=by
   rw[c,g];exact f
 have w:=_SP.toAP_min_max o' f';refine ⟨o,f,?_,?_⟩
 . rcases q with v0 | y
   . left;exact v0
   . right;have x:=_k b e v n l y;rw[_A3.f30] at x;simp only[_SP.f35,c,g];omega
 . rcases r with ⟨x,h2⟩ | ⟨x,h2⟩
   . left;have ha:=_c b e v n l x;have z':=_c b e v n l h2;rw[_A3.f30,hh] at ha;rw[w.1];omega
   . right;have ha:=_k b e v n l x;have z':=_k b e v n l h2;rw[_A3.f29,hh] at ha;rw[w.2];omega
def _e1 (k m:ℤ) (b c:_e):Prop :=
 b.mx.eval k m < c.mn.eval k m∨c.mx.eval k m < b.mn.eval k m ∨
 (2 ∣ b.sl∧2 ∣ c.sl∧b.off.eval k m%2≠c.off.eval k m%2) ∨
 (3 ∣ b.sl∧3 ∣ c.sl∧b.off.eval k m%3≠c.off.eval k m%3)
lemma _i0 {k m:ℤ} {g f:_e} (h:_e1 k m g f):_e1 k m f g:=by
 rcases h with h | h | ⟨c,b,e⟩ | ⟨c,b,e⟩
 . exact Or.inr (Or.inl h)
 . exact Or.inl h
 . exact Or.inr (Or.inr (Or.inl ⟨b,c,e.symm⟩))
 . exact Or.inr (Or.inr (Or.inr ⟨b,c,e.symm⟩))
lemma _f8 {b c:_e} {k m d:ℤ}
  (t:b.sl%d=0) (l:c.sl%d=0)
  (q:(b.off.c1-c.off.c1)%d=0) (o:(b.off.c2-c.off.c2)%d=0)
  (r:(b.off.c0-c.off.c0)%d≠0) :
  d ∣ b.sl∧d ∣ c.sl∧b.off.eval k m%d≠c.off.eval k m%d:=by
 simp only[_A3.eval];refine ⟨_DZ t,_DZ l,fun e=>?_⟩;rcases _DZ q with ⟨v,n⟩;rcases _DZ o with ⟨w,u⟩
 have g:(b.off.c0+b.off.c1*k+b.off.c2*m)-(c.off.c0+c.off.c1*k+c.off.c2*m) =
   (b.off.c0-c.off.c0)+d*(v*k+w*m):=by linear_combination k*n+m*u
 have f:((b.off.c0+b.off.c1*k+b.off.c2*m)-(c.off.c0+c.off.c1*k+c.off.c2*m))%d=0:=by
  rw[Int.sub_emod,e,sub_self,Int.zero_emod]
 rw[g,Int.add_mul_emod_self_left] at f;exact r f
lemma _x {v u:_e} {f37 f38 f39 f40 f41 f42 f43 k m:ℤ}
   (l:0 < f39) (n:0 < f42)
   (w:f37<=k) (t:f38*k+f40<=f39*m) (q:f42*m<=f41*k+f43)
   (r:_o v u f37 f38 f39 f40 f41 f42 f43=true) :
   _e1 k m v u:=by
 dsimp only[_o] at r;simp only[_O,_A] at r;rcases r with (o | ⟨⟨⟨⟨g,f⟩,c⟩,b⟩,e⟩) | ⟨⟨⟨⟨g,f⟩,c⟩,b⟩,e⟩
 . right;left;have h:=_n l n w t q o;omega
 . right;right;left;exact _f8 (_U g) (_U f) (_U c) (_U b) (_U e)
 . right;right;right;exact _f8 (_U g) (_U f) (_U c) (_U b) (_U e)
lemma _b2 {q n:_e} {f37 f38 f39 f40 f41 f42 f43 k m:ℤ}
   (c:0 < f39) (b:0 < f42)
   (o:f37<=k) (g:f38*k+f40<=f39*m) (f:f42*m<=f41*k+f43)
   (r:_a4 q n f37 f38 f39 f40 f41 f42 f43=true) :
   _e1 k m q n:=by
 simp only[_a4,_O] at r;rcases r with l | e
 . left;have h:=_n c b o g f l;omega
 . exact _x c b o g f e
lemma _d3 {b c:_SP} {f37 f38 f39 f40 f41 f42 f43 k m:ℤ}
  (g:0 < f39) (q:0 < f42)
  (x:f37<=k) (v:f38*k+f40<=f39*m) (r:f42*m<=f41*k+f43)
  (n:0<=b.lo.eval k m) (t:1<=b.hi.eval k m-b.lo.eval k m)
  (o:0<=c.lo.eval k m) (u:1<=c.hi.eval k m-c.lo.eval k m)
  (w:_y b c f37 f38 f39 f40 f41 f42 f43=true) :
  _AP2.f23 (b.f0.f35 k m) (c.f0.f35 k m):=by
 have l:=_b2 g q x v r w;have hlo1':0<=b.f0.lo.eval k m:=(by simp only[_SP.f0];split_ifs<;>exact n);have hd1':1<=b.f0.hi.eval k m-b.f0.lo.eval k m:=(by simp only[_SP.f0];split_ifs<;>exact t);have hlo2':0<=c.f0.lo.eval k m:=(by simp only[_SP.f0];split_ifs<;>exact o);have hd2':1<=c.f0.hi.eval k m-c.f0.lo.eval k m:=(by simp only[_SP.f0];split_ifs<;>exact u);have e:=_SP.toAP_min_max hlo1' hd1';have f:=_SP.toAP_min_max hlo2' hd2';dsimp only[_e1,_a9] at l;dsimp only[_AP2.f23];rw[e.1,e.2,f.1,f.2];exact l
lemma _h0 (x:ℤ × _e) (b:List (ℤ × _e)) :
  (_f5 x b).Perm (x::b):=by
 induction b with
 | nil=>exact List.Perm.refl _
 | cons y ys ih =>
  dsimp only[_f5];split_ifs
  . exact List.Perm.refl _
  . exact (ih.cons y).trans (List.Perm.swap x y ys)
lemma _g7 (b:List (ℤ × _e)):(_g9 b).Perm b:=by
 induction b with
 | nil=>exact List.Perm.refl _
 | cons x b ih=>exact (_h0 x _).trans (ih.cons x)
lemma _h3 (e c:ℤ) (b:List _e) :
  (_h9 e c b).Perm b:=by
 simpa[_h9,List.map_map,Function.comp_def] using (_g7 (b.map fun p=>(p.mn.eval e c,p))).map Prod.snd
lemma _e8 {f37 f38 f39 f40 f41 f42 f43:ℤ} {p:_e} {b:List _e}
  (c:_b8 f37 f38 f39 f40 f41 f42 f43 (p::b)=true) :
  _b8 f37 f38 f39 f40 f41 f42 f43 b=true:=by
 cases b with
 | nil=>rfl
 | cons q tl=>simp only[_b8,_A] at c;exact c.2
lemma _h2 {f37 f38 f39 f40 f41 f42 f43 k m:ℤ}
  (f:0 < f39) (e:0 < f42)
  (u:f37<=k) (t:f38*k+f40<=f39*m) (n:f42*m<=f41*k+f43) :
  ∀ {p:_e} {b:List _e},
  _b8 f37 f38 f39 f40 f41 f42 f43 (p::b)=true ->
  ∀ q ∈ b,p.mn.eval k m<=q.mn.eval k m:=by
 intro p b
 induction b generalizing p with
 | nil=>intro _ q g;simp at g
 | cons r tl ih =>
  intro l q g;simp only[_b8,_A] at l
  have c:p.mn.eval k m<=r.mn.eval k m:=by
    have h:=_n f e u t n l.1;omega
  rcases List.mem_cons.mp g with rfl | o
  . exact c
  . exact le_trans c (ih l.2 q o)
lemma _g1 {f37 f38 f39 f40 f41 f42 f43 k m:ℤ}
  (c:0 < f39) (e:0 < f42)
  (u:f37<=k) (l:f38*k+f40<=f39*m) (g:f42*m<=f41*k+f43)
  {p:_e}:∀ {b:List _e},
  _b8 f37 f38 f39 f40 f41 f42 f43 b=true ->
  _f4 p f37 f38 f39 f40 f41 f42 f43 b=true ->
  ∀ q ∈ b,_e1 k m p q:=by
 intro b
 induction b with
 | nil=>intro _ _ q t;simp at t
 | cons r tl ih =>
  intro v hs q t;simp only[_f4] at hs;split_ifs at hs with o
  . have n:p.mx.eval k m < r.mn.eval k m:=by
      have h:=_n c e u l g o;omega
    rcases List.mem_cons.mp t with rfl | f
    . exact Or.inl n
    . exact Or.inl (lt_of_lt_of_le n (_h2 c e u l g v q f))
  . simp only[_A] at hs;rcases List.mem_cons.mp t with rfl | f
    . exact _x c e u l g hs.1
    . exact ih (_e8 v) hs.2 q f
lemma _g2 {f37 f38 f39 f40 f41 f42 f43 k m:ℤ}
  (f:0 < f39) (e:0 < f42)
  (n:f37<=k) (l:f38*k+f40<=f39*m) (g:f42*m<=f41*k+f43) :
  ∀ {b:List _e},
  _b8 f37 f38 f39 f40 f41 f42 f43 b=true ->
  _f3 f37 f38 f39 f40 f41 f42 f43 b=true ->
  b.Pairwise (_e1 k m):=by
 intro b
 induction b with
 | nil=>intro _ _;simp
 | cons p rest ih =>
  intro o hs;simp only[_f3,_A] at hs;have c:=_e8 o;exact List.pairwise_cons.mpr ⟨_g1 f e n l g c hs.1,ih c hs.2⟩
lemma _c3 {f37 f38 f39 f40 f41 f42 f43 k m:ℤ}
  (e:0 < f39) (c:0 < f42)
  (n:f37<=k) (g:f38*k+f40<=f39*m) (f:f42*m<=f41*k+f43) :
  ∀ {b:List _e},
  _r b f37 f38 f39 f40 f41 f42 f43=true ->
  b.Pairwise (_e1 k m):=by
 intro b
 induction b with
 | nil=>intro _;simp
 | cons p rest ih =>
  intro hs;simp only[_r,_A,_AL] at hs;exact List.pairwise_cons.mpr ⟨fun q l=>_b2 e c n g f (hs.1 q l),ih hs.2⟩
lemma _b4 {g:List _SP} {f37 f38 f39 f40 f41 f42 f43 k m:ℤ}
  (o:0 < f39) (r:0 < f42)
  (hk:f37<=k) (y:f38*k+f40<=f39*m) (v:f42*m<=f41*k+f43)
  (e:∀ sp ∈ g,0<=sp.lo.eval k m∧1<=sp.hi.eval k m-sp.lo.eval k m)
  (c:_z (g.map _a9) f37 f38 f39 f40 f41 f42 f43=true) :
  (g.map (fun sp=>sp.f0.f35 k m)).Pairwise _AP2.f23:=by
 have b:(g.map _a9).Pairwise (_e1 k m):=by
  simp only[_z] at c;split_ifs at c with t
  . exact ((_h3 _ _ _).pairwise_iff (fun h=>_i0 h)).mp (_g2 o r hk y v t c)
  . exact _c3 o r hk y v c
 rw[List.pairwise_map] at b ⊢;refine List.Pairwise.imp_of_mem ?_ b;intro f l v0 z w;have u:=e f v0;have x:=e l z;have hlo1':0<=f.f0.lo.eval k m:=(by simp only[_SP.f0];split_ifs<;>exact u.1);have hd1':1<=f.f0.hi.eval k m-f.f0.lo.eval k m:=(by simp only[_SP.f0];split_ifs<;>exact u.2);have hlo2':0<=l.f0.lo.eval k m:=(by simp only[_SP.f0];split_ifs<;>exact x.1);have hd2':1<=l.f0.hi.eval k m-l.f0.lo.eval k m:=(by simp only[_SP.f0];split_ifs<;>exact x.2);have n:=_SP.toAP_min_max hlo1' hd1';have q:=_SP.toAP_min_max hlo2' hd2';dsimp only[_e1,_a9] at w;dsimp only[_AP2.f23];rw[n.1,n.2,q.1,q.2];exact w
def _b6 (b:List _SP) (k m:ℤ) (p:ℕ) (f:ℕ->ℤ):Prop :=
 ∀ j < p,∃ sp ∈ b,
  0<=sp.lo.eval k m ∧
  (sp.lo.eval k m).toNat<=j∧j < (sp.hi.eval k m).toNat ∧
  f j=sp.sl*(j:ℤ)+sp.off.eval k m
def _i (p:_A3) (g f:ℕ):Option (List _SP) :=
 if g=2 then
  if _t p 0 then
   let m:=_e2 p 0;let b:ℤ:=(((f/2)%2:ℕ):ℤ)
   if _t m b then
    let c:=_s (_e2 m b) (aC 1)
    some [
     ⟨aC 0,c,2,_g m (aC 1)⟩,
     ⟨c,m,2,_g (_i3 m) (aC 1)⟩,
     ⟨m,_g p c,2,_s (_i3 m) (aC 2)⟩,
     ⟨_g p c,p,2,_s (aSc (-3) m) (aC 2)⟩
    ]
   else none
  else none
 else if g=3 then
  let e:=_g p (aC 1)
  if _t e 0 then
   let m:=_e2 e 0;let f':=(f+11)%12;let b:ℤ:=(((f'/2)%2:ℕ):ℤ)
   if _t m b then
    let c:=_s (_e2 m b) (aC 1)
    some [
     ⟨aC 0,c,2,_g m (aC 1)⟩,
     ⟨c,m,2,_g (_i3 m) (aC 1)⟩,
     ⟨m,_g e c,2,_s (_i3 m) (aC 2)⟩,
     ⟨_g e c,e,2,_s (aSc (-3) m) (aC 2)⟩,
     ⟨e,p,0,e⟩
    ]
   else none
  else none
 else
  let b:=((g%2:ℕ):ℤ)
  if _t p b then
   let h:=_e2 p b
   some [
    ⟨aC 0,h,2,aC 1⟩,
    ⟨h,p,2,aSc (-2) h⟩
   ]
  else none
lemma _d5 {b:_A3} {f:ℕ} {k m:ℤ} {p:ℕ}
   (q:b.eval k m=(p:ℤ)) (hr6:p%6=2) (hr12:p%12=f) (h8:8<=p)
   (u:_t b 0=true)
   (r:_t (_e2 b 0) (((f/2)%2:ℕ):ℤ)=true) :
   let mA:=_e2 b 0;let g:=_s (_e2 mA (((f/2)%2:ℕ):ℤ)) (aC 1)
   _b6 [⟨aC 0,g,2,_g mA (aC 1)⟩,
         ⟨g,mA,2,_g (_i3 mA) (aC 1)⟩,
         ⟨mA,_g b g,2,_s (_i3 mA) (aC 2)⟩,
         ⟨_g b g,b,2,_s (aSc (-3) mA) (aC 2)⟩]
     k m p (fun j=>(_j p j:ℤ)):=by
 intro mA g j hj;have hmE:=_A3.f33 (k:=k) (m:=m) u;have n:=_A3.f33 (k:=k) (m:=m) r;have c:mA.eval k m=((p/2:ℕ):ℤ):=(by dsimp only[mA];omega);have l:(f/2)%2=(p/2)%2:=(by omega)
 have n':2*(_e2 mA (((f/2)%2:ℕ):ℤ)).eval k m+(((f/2)%2:ℕ):ℤ)=((p/2:ℕ):ℤ):=by
   rw[<- c];exact n
 have e:g.eval k m=(((p/2)/2+1:ℕ):ℤ):=by
   dsimp only[g];rw[_A3.f29,_A3.f28];have hrem:(((f/2)%2:ℕ):ℤ)=(((p/2)%2:ℕ):ℤ):=(by exact_mod_cast l);omega
 by_cases o:j < p/2/2+1
 . refine ⟨⟨aC 0,g,2,_g mA (aC 1)⟩,by simp,by simp[_A3.f28],?_,?_,?_⟩
   . simp[_A3.f28]
   . rw[e];omega
   . simp only[_j,_IP o,_A3.f30,_A3.f28,c];omega
 . by_cases t:j < p/2
   . refine ⟨⟨g,mA,2,_g (_i3 mA) (aC 1)⟩,by simp,by dsimp only;omega,?_,?_,?_⟩
     . rw[e];omega
     . rw[c];omega
     . simp only[_j,_IN o,_IP t,_A3.f30,_A3.f31,_A3.f28,c];omega
   . by_cases v:j < p-(p/2/2+1)
     . refine ⟨⟨mA,_g b g,2,_s (_i3 mA) (aC 2)⟩,by simp,by dsimp only;omega,?_,?_,?_⟩
       . rw[c];omega
       . rw[_A3.f30,q,e];omega
       . simp only[_j,_IN o,_IN t,_IP v,_A3.f29,_A3.f31,_A3.f28,c];omega
     . refine ⟨⟨_g b g,b,2,_s (aSc (-3) mA) (aC 2)⟩,by simp,?_,?_,?_,?_⟩
       . rw[_A3.f30,q,e];omega
       . rw[_A3.f30,q,e];omega
       . rw[q];omega
       . simp only[_j,_IN o,_IN t,_IN v,_A3.f29,_A3.f32,_A3.f28,c];omega
lemma _e3 {b:_A3} {w n:ℕ} {y:List _SP} {k m:ℤ} {p:ℕ}
   (u:b.eval k m=(p:ℤ)) (l:p%6=w) (f:(p%6=2∨p%6=3)->p%12=n)
   (v0:p%6=2->8<=p) (z:p%6=3->9<=p)
   (e:_i b w n=some y) :
   _b6 y k m p (fun j=>(_b p j:ℤ)):=by
 simp only[_i] at e;split_ifs at e with h2 hv1 hv2 h3 hv3 hv4 hvp
 . cases e
   intro j hj;have q:_b p j=_j p j:=(by simp[_b,l,h2]);rcases _d5 u (by omega) (f (Or.inl (by omega))) (v0 (by omega)) hv1 hv2 j hj with ⟨sp,hm,h0,v,r,t⟩;exact ⟨sp,hm,h0,v,r,by dsimp only;rw[q];exact t⟩
 . cases e
   intro j hj;have q:_b p j=_v p j:=(by simp[_b,l,h3]);have h9:9<=p:=z (by omega);have hr12_3:p%12=n:=f (Or.inr (by omega))
   by_cases g:j < p-1
   . have x:(_g b (aC 1)).eval k m=((p-1:ℕ):ℤ):=by
       rw[_A3.f30,_A3.f28,u];omega
     have l':(p-1)%6=2:=(by omega);have f':(p-1)%12=(n+11)%12:=(by omega);rcases _d5 x l' f' (by omega) hv3 hv4 j g with ⟨sp,o,h0,v,r,t⟩;refine ⟨sp,?_,h0,v,r,by dsimp only;rw[q,_v,_IP g];exact t⟩;simp only[List.mem_cons,_MN,or_false] at o ⊢;rcases o with rfl | rfl | rfl | rfl<;>simp
   . refine ⟨⟨_g b (aC 1),b,0,_g b (aC 1)⟩,by simp,?_,?_,?_,?_⟩
     . rw[_A3.f30,_A3.f28,u];omega
     . rw[_A3.f30,_A3.f28,u];omega
     . rw[u];omega
     . dsimp only;rw[q,_v,_IN g,_A3.f30,_A3.f28,u];omega
 . cases e
   intro j hj;have q:_b p j=_b7 p j:=(by simp[_b,l,h2,h3]);have hhE:=_A3.f33 (k:=k) (m:=m) hvp;have c:(_e2 b ((w%2:ℕ):ℤ)).eval k m=((p/2:ℕ):ℤ):=(by omega)
   by_cases g:j < p/2
   . refine ⟨⟨aC 0,_e2 b ((w%2:ℕ):ℤ),2,aC 1⟩,by simp,by simp[_A3.f28],?_,?_,?_⟩
     . simp[_A3.f28]
     . rw[c];omega
     . dsimp only;rw[q,_b7,_IP g,_A3.f28];omega
   . refine ⟨⟨_e2 b ((w%2:ℕ):ℤ),b,2,aSc (-2) (_e2 b ((w%2:ℕ):ℤ))⟩,by simp,?_,?_,?_,?_⟩
     . rw[c];omega
     . rw[c];omega
     . rw[u];omega
     . dsimp only;rw[q,_b7,_IN g,_A3.f32,c];omega
def _a1 (p:_A3) (e c:ℕ) (s:Fin 4):Option (List _SP) :=
 match _i p e c with
 | none=>none
 | some raw =>
  let b:=_g p (aC 1)
  match s.1 with
  | 0=>some raw
  | 1=>some (raw.map fun sp=>⟨sp.lo,sp.hi,-sp.sl,_g b sp.off⟩)
  | 2=>some (raw.reverse.map fun sp=>⟨_g p sp.hi,_g p sp.lo,-sp.sl,_s (aSc sp.sl b) sp.off⟩)
  | _=>some (raw.reverse.map fun sp=>⟨_g p sp.hi,_g p sp.lo,sp.sl,_g b (_s (aSc sp.sl b) sp.off)⟩)
lemma _d1 {b:_A3} {r6 q:ℕ} {s:Fin 4} {v1:List _SP} {k m:ℤ} {p:ℕ}
  (o:b.eval k m=(p:ℤ)) (v3:p%6=r6) (v2:(p%6=2∨p%6=3)->p%12=q)
  (y:p%6=2->8<=p) (x:p%6=3->9<=p)
  (r:∀ raw,_i b r6 q=some raw->∀ sp ∈ raw,sp.hi.eval k m<=(p:ℤ))
  (c:_a1 b r6 q s=some v1) :
  _b6 v1 k m p (fun j=>(_m p s j:ℤ)):=by
 simp only[_a1] at c
 cases hraw:_i b r6 q with
 | none=>rw[hraw] at c;cases c
 | some raw =>
  rw[hraw] at c;have f:=_e3 o v3 v2 y x hraw;have v:=r raw hraw;rcases s with ⟨sv,hsv⟩
  match sv with
  | 0 =>
   cases c;exact f
  | 1 =>
   cases c;intro j t
   rcases f j t with ⟨sp,e,h0,v0,w,g⟩;dsimp only at g;have v4:=_h y x t
   refine ⟨⟨sp.lo,sp.hi,-sp.sl,_g (_g b (aC 1)) sp.off⟩,
     _MM.mpr ⟨sp,e,rfl⟩,h0,v0,w,?_⟩
   dsimp only;simp only[_m,_A3.f30,_A3.f28,o]
   have:((p-1 - _b p j:ℕ):ℤ)=(p:ℤ)-1 - (_b p j:ℤ):=by omega
   linarith
  | 2 =>
   cases c;intro j t
   have t':p-1 - j < p:=(by omega);rcases f (p-1 - j) t' with ⟨sp,e,h0,v0,w,g⟩;dsimp only at g;have u:=v sp e
   refine ⟨⟨_g b sp.hi,_g b sp.lo,-sp.sl,_s (aSc sp.sl (_g b (aC 1))) sp.off⟩,
     _MM.mpr ⟨sp,List.mem_reverse.mpr e,rfl⟩,?_,?_,?_,?_⟩
   . rw[_A3.f30,o];omega
   . rw[_A3.f30,o];omega
   . rw[_A3.f30,o];omega
   . dsimp only;simp only[_m,_A3.f29,_A3.f32,_A3.f30,_A3.f28,o];have l:((p-1 - j:ℕ):ℤ)=(p:ℤ)-1 - (j:ℤ):=(by omega);rw[l] at g;rw[g];ring
  | 3 =>
   cases c;intro j t
   have t':p-1 - j < p:=(by omega);rcases f (p-1 - j) t' with ⟨sp,e,h0,v0,w,g⟩;dsimp only at g;have u:=v sp e;have v4:=_h y x t'
   refine ⟨⟨_g b sp.hi,_g b sp.lo,sp.sl,_g (_g b (aC 1)) (_s (aSc sp.sl (_g b (aC 1))) sp.off)⟩,
     _MM.mpr ⟨sp,List.mem_reverse.mpr e,rfl⟩,?_,?_,?_,?_⟩
   . rw[_A3.f30,o];omega
   . rw[_A3.f30,o];omega
   . rw[_A3.f30,o];omega
   . dsimp only;simp only[_m,_A3.f29,_A3.f32,_A3.f30,_A3.f28,o];have l:((p-1 - j:ℕ):ℤ)=(p:ℤ)-1 - (j:ℤ):=(by omega);have z:((p-1 - _b p (p-1 - j):ℕ):ℤ)=(p:ℤ)-1 - (_b p (p-1 - j):ℤ):=(by omega);rw[l] at g;rw[z,g];ring
  | n+4=>omega
lemma _d4 {n:_A3} {t f:ℕ} {r:List _SP} {k m:ℤ} {p:ℕ}
   (q:n.eval k m=(p:ℤ)) (hr6:p%6=t) (_hr12:(p%6=2∨p%6=3)->p%12=f)
   (v:p%6=2->8<=p) (u:p%6=3->9<=p)
   (c:_i n t f=some r) :
   ∀ sp ∈ r,sp.hi.eval k m<=(p:ℤ):=by
 simp only[_i] at c;split_ifs at c with h2 hv1 hv2 h3 hv3 hv4 hvp
 . cases c
   have l:=_A3.f33 (k:=k) (m:=m) hv1;have o:=_A3.f33 (k:=k) (m:=m) hv2;have h8:8<=p:=v (by omega);have e:(0:ℤ)<=(((f/2)%2:ℕ):ℤ):=(by omega);have g:(((f/2)%2:ℕ):ℤ)<=1:=(by omega);intro sp b;simp only[List.mem_cons,_MN,or_false] at b;rcases b with rfl | rfl | rfl | rfl
   . dsimp only;simp only[_A3.f29,_A3.f28];omega
   . dsimp only;omega
   . dsimp only;simp only[_A3.f30,_A3.f29,_A3.f28,q];omega
   . dsimp only;omega
 . cases c
   have l:=_A3.f33 (k:=k) (m:=m) hv3;have o:=_A3.f33 (k:=k) (m:=m) hv4;have h9:9<=p:=u (by omega);have e:(0:ℤ)<=((((f+11)%12/2)%2:ℕ):ℤ):=(by omega);have g:((((f+11)%12/2)%2:ℕ):ℤ)<=1:=(by omega);intro sp b;simp only[List.mem_cons,_MN,or_false] at b;rcases b with rfl | rfl | rfl | rfl | rfl
   . dsimp only;simp only[_A3.f29,_A3.f28,_A3.f30,q] at l o ⊢;omega
   . dsimp only;simp only[_A3.f30,_A3.f28,q] at l ⊢;omega
   . dsimp only;simp only[_A3.f30,_A3.f29,_A3.f28,q] at l o ⊢;omega
   . dsimp only;simp only[_A3.f30,_A3.f28,q];omega
   . dsimp only;omega
 . cases c
   have hhE:=_A3.f33 (k:=k) (m:=m) hvp;have hrem_le:((t%2:ℕ):ℤ)<=1:=(by omega);intro sp b;simp only[List.mem_cons,_MN,or_false] at b;have e:(0:ℤ)<=((t%2:ℕ):ℤ):=(by omega);rcases b with rfl | rfl<;>(dsimp only;omega)
def _w (p L Mm1:_A3) (f37 f38 f39 f40 f41 f42 f43:ℤ) (sp:_SP) :
  Option (List _SP) :=
 let g:=_g p (aC 1);let b:=_g g sp.off
 if sp.sl=0 then
  if b==aC 0 then some [⟨sp.lo,sp.hi,0,Mm1⟩]
  else if _a b 1 f37 f38 f39 f40 f41 f42 f43 ||
        _l b (-1) f37 f38 f39 f40 f41 f42 f43 then
   some [⟨sp.lo,sp.hi,0,_s L sp.off⟩]
  else none
 else if decide (b.c0%sp.sl=0)&&decide (b.c1%sp.sl=0)&&decide (b.c2%sp.sl=0) then
  let c:_A3:=⟨b.c0/sp.sl,b.c1/sp.sl,b.c2/sp.sl⟩
  if _a (_g c sp.lo) 0 f37 f38 f39 f40 f41 f42 f43 &&
    _a (_g sp.hi c) 1 f37 f38 f39 f40 f41 f42 f43 then
   let f:=if _a (_g c sp.lo) 1 f37 f38 f39 f40 f41 f42 f43
         then [⟨sp.lo,c,sp.sl,_s L sp.off⟩]
         else if _l (_g c sp.lo) 0 f37 f38 f39 f40 f41 f42 f43 then []
         else []
   let l:=[⟨c,_s c (aC 1),0,Mm1⟩]
   let e:=if _a (_g sp.hi c) 2 f37 f38 f39 f40 f41 f42 f43
          then [⟨_s c (aC 1),sp.hi,sp.sl,_s L sp.off⟩]
          else []
   if (_a (_g c sp.lo) 1 f37 f38 f39 f40 f41 f42 f43 ||
       _l (_g c sp.lo) 0 f37 f38 f39 f40 f41 f42 f43) &&
      (_a (_g sp.hi c) 2 f37 f38 f39 f40 f41 f42 f43 ||
       _l (_g sp.hi c) 1 f37 f38 f39 f40 f41 f42 f43) then
     some (f++l++e)
   else none
  else if _l (_g c sp.lo) (-1) f37 f38 f39 f40 f41 f42 f43 ||
        _a (_g c sp.hi) 0 f37 f38 f39 f40 f41 f42 f43 then
   some [⟨sp.lo,sp.hi,sp.sl,_s L sp.off⟩]
  else none
 else
  if (decide (sp.sl%2=0)&&decide (b.c1%2=0)&&decide (b.c2%2=0)&&decide (b.c0%2≠0)) then
   some [⟨sp.lo,sp.hi,sp.sl,_s L sp.off⟩]
  else none
def _a3 {α β:Type*} (f:α->Option (List β)):List α->Option (List β)
 | []=>some []
 | a::as =>
  match f a,_a3 f as with
  | some xs,some ys=>some (xs++ys)
  | _,_=>none
def _c4 (isLast f19:Bool) (md:Fin 3) (p:_A3) (c b:ℕ) (s:Fin 4)
  (L Mm1:_A3) (f37 f38 f39 f40 f41 f42 f43:ℤ):Option (List _SP) :=
 if !isLast then
  match md.1 with
  | 0=>some [⟨aC 0,p,1,L⟩]
  | 1=>some [⟨aC 0,p,-1,_s L (_g p (aC 1))⟩]
  | _ =>
   match _a1 p c b s with
   | none=>none
   | some qp=>some (qp.map fun sp=>⟨sp.lo,sp.hi,sp.sl,_s L sp.off⟩)
 else
  match md.1 with
  | 0 =>
   if f19 then some [⟨aC 0,_g p (aC 1),1,L⟩,⟨_g p (aC 1),p,0,Mm1⟩]
   else some [⟨aC 0,aC 1,0,Mm1⟩,⟨aC 1,p,1,_g L (aC 1)⟩]
  | 1 =>
   if f19 then some [⟨aC 0,_g p (aC 1),-1,_s L (_g p (aC 2))⟩,⟨_g p (aC 1),p,0,Mm1⟩]
   else some [⟨aC 0,aC 1,0,Mm1⟩,⟨aC 1,p,-1,_s L (_g p (aC 1))⟩]
  | _ =>
   match _a1 p c b s with
   | none=>none
   | some qp=>_a3 (_w p L Mm1 f37 f38 f39 f40 f41 f42 f43) qp
def _g6 (f37 f38 f39 f40 f41 f42 f43:ℤ) (b c:_SP):Option (List _SP) :=
 let e:Option _A3 :=
  if b.lo==c.lo then some b.lo
  else if _d b.lo c.lo 0 f37 f38 f39 f40 f41 f42 f43 then some b.lo
  else if _d c.lo b.lo 0 f37 f38 f39 f40 f41 f42 f43 then some c.lo
  else none
 let f:Option _A3 :=
  if b.hi==c.hi then some b.hi
  else if _d c.hi b.hi 0 f37 f38 f39 f40 f41 f42 f43 then some b.hi
  else if _d b.hi c.hi 0 f37 f38 f39 f40 f41 f42 f43 then some c.hi
  else none
 match e,f with
 | some lo,some hi =>
  if _d lo hi 0 f37 f38 f39 f40 f41 f42 f43 then some []
  else some [⟨lo,hi,b.sl-c.sl,_g b.off c.off⟩]
 | _,_=>none
def _i4 (b c:List _SP) (f37 f38 f39 f40 f41 f42 f43:ℤ):Option (List _SP) :=
 _a3 (fun e=>_a3 (_g6 f37 f38 f39 f40 f41 f42 f43 e) c) b
lemma _b1 {α β:Type*} {f:α->Option (List β)} {l:List α} {c:List β}
  (h:_a3 f l=some c) {a:α} (q:a ∈ l) :
  ∃ xs,f a=some xs∧∀ b ∈ xs,b ∈ c:=by
 induction l generalizing c with
 | nil=>cases q
 | cons x xs ih =>
  simp only[_a3] at h
  cases hfx:f x with
  | none=>rw[hfx] at h;cases h
  | some ys =>
   rw[hfx] at h
   cases hfr:_a3 f xs with
   | none=>rw[hfr] at h;cases h
   | some zs =>
    rw[hfr] at h;cases h;rcases List.mem_cons.mp q with rfl | e
    . exact ⟨ys,hfx,fun b o=>List.mem_append_left zs o⟩
    . rcases ih hfr e with ⟨r,n,g⟩;exact ⟨r,n,fun b o=>List.mem_append_right ys (g b o)⟩
lemma _a2 {pa pb u:List _SP} {f37 f38 f39 f40 f41 f42 f43 k m:ℤ} {p:ℕ}
  {fa fb:ℕ->ℤ}
  (t:0 < f39) (v1:0 < f42)
  (hk:f37<=k) (v9:f38*k+f40<=f39*m) (v5:f42*m<=f41*k+f43)
  (v4:_b6 pa k m p fa) (v8:_b6 pb k m p fb)
  (y:_i4 pa pb f37 f38 f39 f40 f41 f42 f43=some u) :
  _b6 u k m p (fun j=>fa j-fb j):=by
 intro j hj;rcases v4 j hj with ⟨c,v6,x,q,o,v⟩;rcases v8 j hj with ⟨e,v3,v7,v2,w,v0⟩;rcases _b1 y v6 with ⟨row,z,l⟩;rcases _b1 z v3 with ⟨cell,b,f⟩;simp only[_g6] at b
 generalize hL:(if (c.lo==e.lo)=true then some c.lo
  else if _d c.lo e.lo 0 f37 f38 f39 f40 f41 f42 f43=true then some c.lo
  else if _d e.lo c.lo 0 f37 f38 f39 f40 f41 f42 f43=true then some e.lo
  else none)=loOpt at b
 generalize hH:(if (c.hi==e.hi)=true then some c.hi
  else if _d e.hi c.hi 0 f37 f38 f39 f40 f41 f42 f43=true then some c.hi
  else if _d c.hi e.hi 0 f37 f38 f39 f40 f41 f42 f43=true then some e.hi
  else none)=hiOpt at b
 cases loOpt with
 | none=>cases b
 | some lo =>
  cases hiOpt with
  | none=>cases b
  | some hi =>
   have g:0<=lo.eval k m∧(lo.eval k m).toNat<=j:=by
     by_cases c0:(c.lo==e.lo)=true
     . rw[_IP c0] at hL;cases hL;exact ⟨x,q⟩
     . rw[_IN c0] at hL
       by_cases c1:_d c.lo e.lo 0 f37 f38 f39 f40 f41 f42 f43=true
       . rw[_IP c1] at hL;cases hL;exact ⟨x,q⟩
       . rw[_IN c1] at hL
         by_cases c2:_d e.lo c.lo 0 f37 f38 f39 f40 f41 f42 f43=true
         . rw[_IP c2] at hL;cases hL;exact ⟨v7,v2⟩
         . rw[_IN c2] at hL;cases hL
   have n:j < (hi.eval k m).toNat:=by
     by_cases c0:(c.hi==e.hi)=true
     . rw[_IP c0] at hH;cases hH;exact o
     . rw[_IN c0] at hH
       by_cases c1:_d e.hi c.hi 0 f37 f38 f39 f40 f41 f42 f43=true
       . rw[_IP c1] at hH;cases hH;exact o
       . rw[_IN c1] at hH
         by_cases c2:_d c.hi e.hi 0 f37 f38 f39 f40 f41 f42 f43=true
         . rw[_IP c2] at hH;cases hH;exact w
         . rw[_IN c2] at hH;cases hH
   by_cases r:_d lo hi 0 f37 f38 f39 f40 f41 f42 f43=true
   . exfalso;have hle:=_n t v1 hk v9 v5 r;omega
   . dsimp only at b;rw[_IN r] at b;cases b
     refine ⟨⟨lo,hi,c.sl-e.sl,_g c.off e.off⟩,
       l _ (f _ (by simp)),g.1,g.2,n,?_⟩
     dsimp only;rw[_A3.f30,v,v0];ring
lemma _c7 {n L Mm1:_A3} {f37 f38 f39 f40 f41 f42 f43 k m:ℤ}
   {p Lnat Mm1nat j:ℕ} {sp:_SP} {v9:List _SP}
   (l:0 < f39) (o:0 < f42)
   (hk:f37<=k) (z:f38*k+f40<=f39*m) (y:f42*m<=f41*k+f43)
   (hp:n.eval k m=(p:ℤ)) (hL:L.eval k m=(Lnat:ℤ)) (hM:Mm1.eval k m=(Mm1nat:ℤ))
   (hp_pos:1<=p)
   (h0:0<=sp.lo.eval k m) (r:(sp.lo.eval k m).toNat<=j) (v:j < (sp.hi.eval k m).toNat)
   (b:_w n L Mm1 f37 f38 f39 f40 f41 f42 f43 sp=some v9) :
   ∃ sp' ∈ v9,0<=sp'.lo.eval k m∧(sp'.lo.eval k m).toNat<=j∧j < (sp'.hi.eval k m).toNat ∧
     (if sp.sl*(j:ℤ)+sp.off.eval k m=((p-1:ℕ):ℤ) then (Mm1nat:ℤ)
      else (Lnat:ℤ)+(sp.sl*(j:ℤ)+sp.off.eval k m)) =
     sp'.sl*(j:ℤ)+sp'.off.eval k m:=by
 simp only[_w] at b
 have w:(_g n (aC 1)).eval k m=((p-1:ℕ):ℤ):=by
   rw[_A3.f30,_A3.f28,hp];omega
 by_cases v4:sp.sl=0
 . rw[_IP v4] at b
   by_cases v0:(_g (_g n (aC 1)) sp.off==aC 0)=true
   . rw[_IP v0] at b;cases b;have w6:_g (_g n (aC 1)) sp.off=aC 0:=_BE.mp v0
     have w0:sp.off.eval k m=((p-1:ℕ):ℤ):=by
       have:=_CA (fun x=>_A3.eval x k m) w6
       rw[_A3.f30,w,_A3.f28] at this;omega
     refine ⟨⟨sp.lo,sp.hi,0,Mm1⟩,by simp,h0,r,v,?_⟩;dsimp only;rw[v4,zero_mul,zero_add,w0,_IP rfl,hM];simp
   . rw[_IN v0] at b
     by_cases g:(_a (_g (_g n (aC 1)) sp.off) 1 f37 f38 f39 f40 f41 f42 f43 ||
         _l (_g (_g n (aC 1)) sp.off) (-1) f37 f38 f39 f40 f41 f42 f43)=true
     . rw[_IP g] at b;cases b
       have q:sp.off.eval k m≠((p-1:ℕ):ℤ):=by
         simp only[_O] at g;rcases g with h1 | h2
         . have:=_c l o hk z y h1
           rw[_A3.f30,w] at this;omega
         . have:=_k l o hk z y h2
           rw[_A3.f30,w] at this;omega
       refine ⟨⟨sp.lo,sp.hi,0,_s L sp.off⟩,by simp,h0,r,v,?_⟩;dsimp only;rw[v4,zero_mul,zero_add,_IN q,_A3.f29,hL];ring
     . rw[_IN g] at b;cases b
 . rw[_IN v4] at b;let c:=_g (_g n (aC 1)) sp.off
   by_cases v1:(decide (c.c0%sp.sl=0)&&decide (c.c1%sp.sl=0)&&decide (c.c2%sp.sl=0))=true
   . rw[_IP v1] at b;simp only[_A,_D] at v1;rcases v1 with ⟨⟨u1,w9⟩,w4⟩;let e:_A3:=⟨c.c0/sp.sl,c.c1/sp.sl,c.c2/sp.sl⟩
     have f:sp.sl*e.eval k m=((p-1:ℕ):ℤ)-sp.off.eval k m:=by
       have h0':sp.sl*(c.c0/sp.sl)=c.c0:=Int.mul_ediv_cancel' (_DZ u1);have h1':sp.sl*(c.c1/sp.sl)=c.c1:=Int.mul_ediv_cancel' (_DZ w9);have h2':sp.sl*(c.c2/sp.sl)=c.c2:=Int.mul_ediv_cancel' (_DZ w4);have w8:sp.sl*(c.c1/sp.sl*k)=c.c1*k:=(by rw[<- mul_assoc,h1']);have w5:sp.sl*(c.c2/sp.sl*m)=c.c2*m:=(by rw[<- mul_assoc,h2'])
       have u0:sp.sl*e.eval k m=c.eval k m:=by
         simp only[e,_A3.eval];rw[mul_add,mul_add,h0',w8,w5]
       rw[u0];dsimp only[c];rw[_A3.f30,w]
     by_cases v8:(_a (_g e sp.lo) 0 f37 f38 f39 f40 f41 f42 f43 &&
         _a (_g sp.hi e) 1 f37 f38 f39 f40 f41 f42 f43)=true
     . rw[_IP v8] at b
       by_cases t:((_a (_g e sp.lo) 1 f37 f38 f39 f40 f41 f42 f43 ||
           _l (_g e sp.lo) 0 f37 f38 f39 f40 f41 f42 f43) &&
           (_a (_g sp.hi e) 2 f37 f38 f39 f40 f41 f42 f43 ||
           _l (_g sp.hi e) 1 f37 f38 f39 f40 f41 f42 f43))=true
       . rw[_IP t] at b;cases b;simp only[_A,_O] at v8 t
         have hjs_ge:sp.lo.eval k m<=e.eval k m:=by
           have:=_c l o hk z y v8.1;rw[_A3.f30] at this;omega
         have hjs_lt:e.eval k m+1<=sp.hi.eval k m:=by
           have:=_c l o hk z y v8.2;rw[_A3.f30] at this;omega
         have w2:0<=e.eval k m:=(by omega)
         by_cases hlt:(j:ℤ) < e.eval k m
         . have v2:_a (_g e sp.lo) 1 f37 f38 f39 f40 f41 f42 f43=true:=by
             rcases t.1 with h1 | h2
             . exact h1
             . exfalso;have:=_k l o hk z y h2;rw[_A3.f30] at this;omega
           have q:sp.sl*(j:ℤ)+sp.off.eval k m≠((p-1:ℕ):ℤ):=by
             intro w1
             have v6:sp.sl*((j:ℤ)-e.eval k m)=0:=by
               have:=f;linarith
             rcases mul_eq_zero.mp v6 with h | h<;>omega
           refine ⟨⟨sp.lo,e,sp.sl,_s L sp.off⟩,?_,h0,r,by dsimp only;omega,?_⟩
           . dsimp only[e,c] at v2 ⊢;simp[v2]
           . dsimp only;rw[_IN q,_A3.f29,hL];ring
         . by_cases w1:(j:ℤ)=e.eval k m
           . refine ⟨⟨e,_s e (aC 1),0,Mm1⟩,by dsimp only[e,c];simp,w2,by dsimp only;omega,by dsimp only;rw[_A3.f29,_A3.f28];omega,?_⟩;dsimp only;rw[w1,f];simp[hM]
           . have u:_a (_g sp.hi e) 2 f37 f38 f39 f40 f41 f42 f43=true:=by
               rcases t.2 with h1 | h2
               . exact h1
               . exfalso;have:=_k l o hk z y h2;rw[_A3.f30] at this;omega
             have q:sp.sl*(j:ℤ)+sp.off.eval k m≠((p-1:ℕ):ℤ):=by
               intro hq
               have v6:sp.sl*((j:ℤ)-e.eval k m)=0:=by
                 have:=f;linarith
               rcases mul_eq_zero.mp v6 with h | h<;>omega
             refine ⟨⟨_s e (aC 1),sp.hi,sp.sl,_s L sp.off⟩,?_,
               by dsimp only;rw[_A3.f29,_A3.f28];omega,by dsimp only;rw[_A3.f29,_A3.f28];omega,v,?_⟩
             . dsimp only[e,c] at u ⊢;simp[u]
             . dsimp only;rw[_IN q,_A3.f29,hL];ring
       . rw[_IN t] at b;cases b
     . rw[_IN v8] at b
       by_cases v3:(_l (_g e sp.lo) (-1) f37 f38 f39 f40 f41 f42 f43 ||
           _a (_g e sp.hi) 0 f37 f38 f39 f40 f41 f42 f43)=true
       . rw[_IP v3] at b;cases b
         have q:sp.sl*(j:ℤ)+sp.off.eval k m≠((p-1:ℕ):ℤ):=by
           intro hq
           have hjeq:(j:ℤ)=e.eval k m:=by
             have v6:sp.sl*((j:ℤ)-e.eval k m)=0:=by
               have:=f;linarith
             rcases mul_eq_zero.mp v6 with h | h<;>omega
           simp only[_O] at v3;rcases v3 with h1 | h2
           . have:=_k l o hk z y h1;rw[_A3.f30] at this;omega
           . have:=_c l o hk z y h2;rw[_A3.f30] at this;omega
         refine ⟨⟨sp.lo,sp.hi,sp.sl,_s L sp.off⟩,by simp,h0,r,v,?_⟩;dsimp only;rw[_IN q,_A3.f29,hL];ring
       . rw[_IN v3] at b;cases b
   . rw[_IN v1] at b
     by_cases v5:(decide (sp.sl%2=0)&&decide (c.c1%2=0)&&decide (c.c2%2=0)&&decide (c.c0%2≠0))=true
     . rw[_IP v5] at b;cases b;simp only[_A,_D] at v5;rcases v5 with ⟨⟨⟨w3,u2⟩,w7⟩,hc0⟩
       have q:sp.sl*(j:ℤ)+sp.off.eval k m≠((p-1:ℕ):ℤ):=by
         intro hq
         have v7:c.eval k m=sp.sl*(j:ℤ):=by
           dsimp only[c];rw[_A3.f30,w];omega
         have hmul_j:(sp.sl*(j:ℤ))%2=0:=(by rw[Int.mul_emod,w3];simp);have hmul1:(c.c1*k)%2=0:=(by rw[Int.mul_emod,u2];simp);have hmul2:(c.c2*m)%2=0:=(by rw[Int.mul_emod,w7];simp);simp only[_A3.eval] at v7;omega
       refine ⟨⟨sp.lo,sp.hi,sp.sl,_s L sp.off⟩,by simp,h0,r,v,?_⟩;dsimp only;rw[_IN q,_A3.f29,hL];ring
     . rw[_IN v5] at b;cases b
lemma _g3 {isLast f19:Bool} {md:Fin 3} {b L Mm1:_A3} {r6 v:ℕ} {s:Fin 4}
  {f37 f38 f39 f40 f41 f42 f43 k m:ℤ} {p Lnat Mm1nat:ℕ} {v7:List _SP}
  (v5:0 < f39) (v8:0 < f42)
  (hk:f37<=k) (w1:f38*k+f40<=f39*m) (v9:f42*m<=f41*k+f43)
  (f:b.eval k m=(p:ℤ)) (z:L.eval k m=(Lnat:ℤ)) (hM:Mm1.eval k m=(Mm1nat:ℤ))
  (v3:p%6=r6) (w:(p%6=2∨p%6=3)->p%12=v)
  (v4:p%6=2->8<=p) (v1:p%6=3->9<=p)
  (c:_c4 isLast f19 md b r6 v s L Mm1 f37 f38 f39 f40 f41 f42 f43=some v7) :
  _b6 v7 k m p (fun j=>(_f p Lnat Mm1nat isLast f19 md s j:ℤ)):=by
 have r:∀ v2,_i b r6 v=some v2->∀ sp ∈ v2,sp.hi.eval k m<=(p:ℤ) :=
  fun v2 hr=>_d4 f v3 w v4 v1 hr
 cases isLast with
 | false =>
  simp only[_c4,Bool.not_false,↓reduceIte] at c;rcases md with ⟨mv,w0⟩
  match mv with
  | 0 =>
   cases c;intro j y
   refine ⟨⟨aC 0,b,1,L⟩,by simp,by simp[_A3.f28],by simp[_A3.f28],by rw[f];omega,?_⟩;simp only[_f,_c9,Bool.not_false,↓reduceIte,z];omega
  | 1 =>
   cases c;intro j y
   refine ⟨⟨aC 0,b,-1,_s L (_g b (aC 1))⟩,by simp,by simp[_A3.f28],by simp[_A3.f28],by rw[f];omega,?_⟩;simp only[_f,_c9,Bool.not_false,↓reduceIte,_A3.f29,_A3.f30,_A3.f28,z,f];omega
  | 2 =>
   cases hq:_a1 b r6 v s with
   | none=>rw[hq] at c;cases c
   | some qp =>
    rw[hq] at c;cases c;have o:=_d1 f v3 w v4 v1 r hq;intro j y;rcases o j y with ⟨sp,u,h0,g,l,e⟩;dsimp only at e;refine ⟨⟨sp.lo,sp.hi,sp.sl,_s L sp.off⟩,_MM.mpr ⟨sp,u,rfl⟩,h0,g,l,?_⟩;dsimp only;simp only[_f,_c9,Bool.not_false,↓reduceIte,_A3.f29,z];omega
  | n+3=>omega
 | true =>
  simp only[_c4,_N,_F,↓reduceIte] at c;rcases md with ⟨mv,w0⟩
  match mv with
  | 0 =>
   cases f19 with
   | true =>
    cases c;intro j y
    by_cases t:j=p-1
    . refine ⟨⟨_g b (aC 1),b,0,Mm1⟩,by simp,by rw[_A3.f30,_A3.f28,f];omega,
       by rw[_A3.f30,_A3.f28,f];omega,by rw[f];omega,?_⟩
      simp only[_f,_N,_F,↓reduceIte,_IP t,hM];omega
    . refine ⟨⟨aC 0,_g b (aC 1),1,L⟩,by simp,by simp[_A3.f28],by simp[_A3.f28],
       by rw[_A3.f30,_A3.f28,f];omega,?_⟩
      simp only[_f,_N,_F,↓reduceIte,_IN t,z];omega
   | false =>
    cases c;intro j y
    by_cases t:j=0
    . refine ⟨⟨aC 0,aC 1,0,Mm1⟩,by simp,by simp[_A3.f28],by simp[_A3.f28],by simp[_A3.f28];omega,?_⟩;simp only[_f,_N,_F,↓reduceIte,_IP t,hM];omega
    . refine ⟨⟨aC 1,b,1,_g L (aC 1)⟩,by simp,by simp[_A3.f28],by simp[_A3.f28];omega,
       by rw[f];omega,?_⟩
      simp only[_f,_N,_F,↓reduceIte,_IN t,_A3.f30,_A3.f28,z];omega
  | 1 =>
   cases f19 with
   | true =>
    cases c;intro j y
    by_cases t:j=p-1
    . refine ⟨⟨_g b (aC 1),b,0,Mm1⟩,by simp,by rw[_A3.f30,_A3.f28,f];omega,
       by rw[_A3.f30,_A3.f28,f];omega,by rw[f];omega,?_⟩
      simp only[_f,_N,_F,↓reduceIte,_IP t,hM];omega
    . refine ⟨⟨aC 0,_g b (aC 1),-1,_s L (_g b (aC 2))⟩,by simp,by simp[_A3.f28],
       by simp[_A3.f28],by rw[_A3.f30,_A3.f28,f];omega,?_⟩
      simp only[_f,_N,_F,↓reduceIte,_IN t,_A3.f29,_A3.f30,_A3.f28,z,f];omega
   | false =>
    cases c;intro j y
    by_cases t:j=0
    . refine ⟨⟨aC 0,aC 1,0,Mm1⟩,by simp,by simp[_A3.f28],by simp[_A3.f28],by simp[_A3.f28];omega,?_⟩;simp only[_f,_N,_F,↓reduceIte,_IP t,hM];omega
    . refine ⟨⟨aC 1,b,-1,_s L (_g b (aC 1))⟩,by simp,by simp[_A3.f28],by simp[_A3.f28];omega,
       by rw[f];omega,?_⟩
      simp only[_f,_N,_F,↓reduceIte,_IN t,_A3.f29,_A3.f30,_A3.f28,z,f];omega
  | 2 =>
   cases hq:_a1 b r6 v s with
   | none=>rw[hq] at c;cases c
   | some qp =>
    rw[hq] at c;have o:=_d1 f v3 w v4 v1 r hq;intro j y;rcases o j y with ⟨sp,u,h0,g,l,e⟩;dsimp only at e;rcases _b1 c u with ⟨sub,v6,x⟩
    rcases _c7 v5 v8 hk w1 v9 f z hM (by omega) h0 g l v6 with
      ⟨sp',v0,h0',g',l',e'⟩
    refine ⟨sp',x sp' v0,h0',g',l',?_⟩;dsimp only;simp only[_f,_N,_F,↓reduceIte]
    by_cases hv:_m p s j=p-1
    . rw[_IP hv];have q:sp.sl*(j:ℤ)+sp.off.eval k m=((p-1:ℕ):ℤ):=(by rw[<- e,hv]);rw[_IP q] at e';exact e'
    . rw[_IN hv];have q:sp.sl*(j:ℤ)+sp.off.eval k m≠((p-1:ℕ):ℤ):=(by rw[<- e];omega);rw[_IN q,<- e] at e';push_cast;exact e'
  | n+3=>omega
def _a6 (sp:_SP) (b:_A3) (f f37:ℤ):Option (List _SP) :=
 let e:=_g b sp.off;let l:_SP:={ lo:=aC 0,hi:=aC 1,sl:=0,off:=b }
 let c:Bool :=
  _a sp.lo 0 f37 0 1 0 0 1 0 &&
  _a (_g sp.hi sp.lo) 1 f37 0 1 0 0 1 0 &&
  _y sp l f37 0 1 0 0 1 0
 if sp.sl==0 then
  if e==aC 0&&_l (_g sp.hi sp.lo) 1 f37 0 1 0 0 1 0 &&
    _a (_g sp.hi sp.lo) 1 f37 0 1 0 0 1 0 then
   some [{ sp with off:=_s b (aC f) }]
  else if c then some [sp] else none
 else if e.c0%sp.sl==0&&e.c1%sp.sl==0&&e.c2%sp.sl==0 then
  let g:_A3:=⟨e.c0/sp.sl,e.c1/sp.sl,e.c2/sp.sl⟩
  if _a (_g g sp.lo) 0 f37 0 1 0 0 1 0 &&
    _a (_g sp.hi g) 1 f37 0 1 0 0 1 0 then
   let o:=if g==sp.lo then [] else [{ sp with hi:=g }];let q:=[{ lo:=g,hi:=_s g (aC 1),sl:=0,off:=_s b (aC f) }];let n:=if _s g (aC 1)==sp.hi then [] else [{ sp with lo:=_s g (aC 1) }]
   some (o++q++n)
  else if c then some [sp] else none
 else if c then some [sp] else none
def _c5 (e:List _SP) (b:_A3) (c f37:ℤ):Option (List _SP) :=
 _a3 (fun sp=>_a6 sp b c f37) e
lemma _c6 {sp:_SP} {c:_A3} {l f37 k:ℤ} {v5:List _SP}
   (hk:f37<=k) (f:_a6 sp c l f37=some v5) :
   ∀ j:ℕ,0<=sp.lo.eval k 0->(sp.lo.eval k 0).toNat<=j->j < (sp.hi.eval k 0).toNat ->
     ∃ q ∈ v5,0<=q.lo.eval k 0∧(q.lo.eval k 0).toNat<=j∧j < (q.hi.eval k 0).toNat ∧
       q.sl*(j:ℤ)+q.off.eval k 0 =
         if sp.sl*(j:ℤ)+sp.off.eval k 0=c.eval k 0 then c.eval k 0+l
         else sp.sl*(j:ℤ)+sp.off.eval k 0:=by
 have y:(0:ℤ) < 1:=(by omega);have v3:(0:ℤ)*k+0<=1*0:=(by omega);have v1:(1:ℤ)*0<=0*k+0:=(by omega);let e:_SP:={ lo:=aC 0,hi:=aC 1,sl:=0,off:=c }
 have v9:(_a sp.lo 0 f37 0 1 0 0 1 0 &&
     _a (_g sp.hi sp.lo) 1 f37 0 1 0 0 1 0 &&
     _y sp e f37 0 1 0 0 1 0)=true ->
     ∀ j:ℕ,(sp.lo.eval k 0).toNat<=j->j < (sp.hi.eval k 0).toNat ->
       sp.sl*(j:ℤ)+sp.off.eval k 0≠c.eval k 0:=by
   intro hd j r u w2;simp only[_A] at hd;have h1:=_c y y hk v3 v1 hd.1.1;have h2:=_c y y hk v3 v1 hd.1.2;rw[_A3.f30] at h2
   have w0:=_d3 y y hk v3 v1 h1 (by omega)
     (by simp[e,_A3.f28]) (by simp[e,_A3.f28]) hd.2
   have w:=_SP.normSingleton_eval (sp:=sp) (k:=k) (m:=0) h1 (by omega) r u
   have v7:=_SP.normSingleton_eval (sp:=e) (k:=k) (m:=0) (j:=0)
     (by simp[e,_A3.f28]) (by simp[e,_A3.f28]) (by simp[e,_A3.f28]) (by simp[e,_A3.f28])
   exact _AP2.disjoint_of_separated w0 (d:=c.eval k 0)
     ⟨j,by simp[_SP.f35,w.2.1,r],by simp[_SP.f35,w.2.2,u],by simp only[_SP.f35];rw[<- w.1];exact w2.symm⟩
     ⟨0,by simp[_SP.f35,v7.2.1,e,_A3.f28],by simp[_SP.f35,v7.2.2,e,_A3.f28],by simp only[_SP.f35];rw[<- v7.1];simp[e]⟩
 have g:∀ {b:Bool},b=(_a sp.lo 0 f37 0 1 0 0 1 0 &&
     _a (_g sp.hi sp.lo) 1 f37 0 1 0 0 1 0&&_y sp e f37 0 1 0 0 1 0) ->
     (if b then some [sp] else none)=some v5 ->
     ∀ j,0<=sp.lo.eval k 0->(sp.lo.eval k 0).toNat<=j->j < (sp.hi.eval k 0).toNat ->
       ∃ q ∈ v5,0<=q.lo.eval k 0∧(q.lo.eval k 0).toNat<=j∧j < (q.hi.eval k 0).toNat ∧
         q.sl*(j:ℤ)+q.off.eval k 0=if sp.sl*(j:ℤ)+sp.off.eval k 0=c.eval k 0 then c.eval k 0+l else sp.sl*(j:ℤ)+sp.off.eval k 0:=by
   intro b hb he j h0 r u;cases b with
   | false=>simp at he
   | true=>simp at he;subst he;exact ⟨sp,by simp,h0,r,u,by rw[_IN (v9 hb.symm j r u)]⟩
 dsimp only[_a6] at f
 by_cases z:sp.sl==0
 . rw[_IP z] at f;have v8:sp.sl=0:=_BE.mp z
   by_cases v:(_g c sp.off==aC 0&&_l (_g sp.hi sp.lo) 1 f37 0 1 0 0 1 0 &&
       _a (_g sp.hi sp.lo) 1 f37 0 1 0 0 1 0)=true
   . rw[_IP v] at f;cases f;simp only[_A,_BE] at v;have w4:=_CA (fun a=>a.eval k 0) v.1.1;rw[_A3.f30,_A3.f28] at w4;intro j h0 r u;exact ⟨{ sp with off:=_s c (aC l) },by simp,h0,r,u,by dsimp only;rw[v8,_IP (by omega),_A3.f29,_A3.f28];omega⟩
   . rw[_IN v] at f;exact g rfl f
 . rw[_IN z] at f;have v8:sp.sl≠0:=fun h=>z (_BE.mpr h);let t:=_g c sp.off
   by_cases n:(t.c0%sp.sl==0&&t.c1%sp.sl==0&&t.c2%sp.sl==0)=true
   . rw[_IP n] at f;simp only[_A,_BE] at n;let o:_A3:=⟨t.c0/sp.sl,t.c1/sp.sl,t.c2/sp.sl⟩
     have v0:sp.sl*o.eval k 0=c.eval k 0-sp.off.eval k 0:=by
       have h0:=Int.mul_ediv_cancel' (_DZ n.1.1);have h1:=Int.mul_ediv_cancel' (_DZ n.1.2);have h2:=Int.mul_ediv_cancel' (_DZ n.2);rw[<- _A3.f30 c sp.off k 0];simp only[o,_A3.eval];rw[mul_add,mul_add,<- mul_assoc,<- mul_assoc,h0,h1,h2]
     by_cases v2:(_a (_g o sp.lo) 0 f37 0 1 0 0 1 0 &&
         _a (_g sp.hi o) 1 f37 0 1 0 0 1 0)=true
     . rw[_IP v2] at f;cases f;simp only[_A] at v2;have v6:=_c y y hk v3 v1 v2.1;rw[_A3.f30] at v6;have v4:=_c y y hk v3 v1 v2.2;rw[_A3.f30] at v4
       intro j h0 r u;have w3:0<=o.eval k 0:=by omega
       by_cases w1:(j:ℤ)=o.eval k 0
       . refine ⟨{ lo:=o,hi:=_s o (aC 1),sl:=0,off:=_s c (aC l) },by dsimp only[o,t];simp,
           w3,by dsimp only;omega,by dsimp only;rw[_A3.f29,_A3.f28];omega,?_⟩
         dsimp only;rw[w1,_IP (by linarith [v0]),_A3.f29,_A3.f28];omega
       . have x:sp.sl*(j:ℤ)+sp.off.eval k 0≠c.eval k 0:=fun w2=>w1 (by
           have:sp.sl*((j:ℤ)-o.eval k 0)=0:=by linarith
           rcases Int.mul_eq_zero.mp this with h0' | h0';exact absurd h0' v8;omega)
         rw[_IN x]
         by_cases hlt:(j:ℤ) < o.eval k 0
         . have x':(o==sp.lo)=false:=by cases y':(o==sp.lo);rfl;have:=_CA (fun a=>a.eval k 0) (_BE.mp y');omega
           exact ⟨{ sp with hi:=o },by dsimp only[o,t] at x' ⊢;simp[x'],h0,r,by dsimp only;omega,rfl⟩
         . have x':(_s o (aC 1)==sp.hi)=false:=by cases y':(_s o (aC 1)==sp.hi);rfl;have:=_CA (fun a=>a.eval k 0) (_BE.mp y');rw[_A3.f29,_A3.f28] at this;omega
           exact ⟨{ sp with lo:=_s o (aC 1) },by dsimp only[o,t] at x' ⊢;simp[x'],
            by dsimp only;rw[_A3.f29,_A3.f28];omega,by dsimp only;rw[_A3.f29,_A3.f28];omega,u,rfl⟩
     . rw[_IN v2] at f;exact g rfl f
   . rw[_IN n] at f;exact g rfl f
lemma _d7 {n l:List _SP} {b:_A3} {e f37 k:ℤ}
  {p:ℕ} {c:ℕ->ℤ} (hk:f37<=k) (o:_b6 n k 0 p c)
  (u:_c5 n b e f37=some l) :
  _b6 l k 0 p (fun j=>if c j=b.eval k 0 then b.eval k 0+e else c j):=fun j hj=>by
 rcases o j hj with ⟨sp,x,h0,v1,v,y⟩;rcases _b1 u x with ⟨xs,w,g⟩;rcases _c6 hk w j h0 v1 v with ⟨q,z,v0,f,t,r⟩;exact ⟨q,g q z,v0,f,t,by dsimp only;rw[y,r]⟩
structure _S1 where
 f66:Fin 6
 f67:Fin 6
 f68:Fin 6
 f69:Fin 6
 f70:Fin 6
 f71:Fin 6
 f72:Fin 3
 f73:Fin 3
 f74:Fin 3
 f75:Fin 3
 f76:Fin 3
 f77:Fin 3
 hs:ℕ
 f51:Bool
 r1:ℤ
 f82:ℤ
 r2:ℤ
 f83:ℤ
 f78:ℕ
 f79:ℕ
 f80:ℕ
 f81:ℕ
 s1:Fin 4
 s2:Fin 4
 m1e:Bool
 f37:ℤ
def _S1.f13 (sp:_S1):_A3:=⟨sp.r1,sp.f82,0⟩
def _S1.f14 (sp:_S1):_A3:=⟨sp.r2,sp.f83,0⟩
def _S1.f2 (sp:_S1) (b:ℕ):_A3 :=
 if b==sp.f66.1||b==sp.f67.1||b==sp.f68.1 then sp.f13 else sp.f14
def _S1.f1 (sp:_S1):ℕ->_A3
 | 0=>let b:=_s sp.f13 sp.f14;if sp.hs==0 then _s b (aC 3) else b
 | n+1=>let c:=_s (sp.f1 n) (sp.f2 n);if sp.hs==n+1 then _s c (aC 3) else c
def _S1.f17 (sp:_S1):_A3 :=
 if sp.hs==0 then _s sp.f13 sp.f14 else _s (sp.f1 (sp.hs-1)) (sp.f2 (sp.hs-1))
def _S1.f10 (sp:_S1):ℕ:=if sp.f51 then sp.hs else sp.hs-1
def _S1.f8 (sp:_S1):_A3 :=
 if sp.f51 then _s sp.f17 (aC 3) else _g sp.f17 (aC 1)
def _S1.f9 (sp:_S1):ℤ:=if sp.f51 then -1 else 1
def _S1.f11 (sp:_S1):List ℕ :=
 [sp.f66.1,sp.f67.1,sp.f68.1,sp.f69.1,sp.f70.1,sp.f71.1]
def _S1.f65 (sp:_S1) (b:Fin 6) (md:Fin 3)
  (e:_A3) (f c:ℕ) (s:Fin 4):Option (List _SP):=do
 let Mm1:=_g (_s (aSc 5 (_s sp.f13 sp.f14)) (aC 3)) (aC 1);let raw <- _c4 (b.1==5) sp.m1e md e f c s (sp.f1 b.1) Mm1 sp.f37 0 1 0 0 1 0
 if b.1==sp.f10 then _c5 raw sp.f8 sp.f9 sp.f37 else some raw
def _S1.f7 (sp:_S1):Option (List (Fin 13 × _SP)):=do
 let c:=sp.f13;let f:=sp.f14;let Mm2:=_g (_s (aSc 5 (_s c f)) (aC 3)) (aC 2);let x1 <- sp.f65 sp.f66 sp.f72 c sp.f78 sp.f79 sp.s1;let y1 <- sp.f65 sp.f67 sp.f73 c sp.f78 sp.f79 sp.s1;let z1 <- sp.f65 sp.f68 sp.f74 c sp.f78 sp.f79 sp.s1;let x2 <- sp.f65 sp.f69 sp.f75 f sp.f80 sp.f81 sp.s2;let y2 <- sp.f65 sp.f70 sp.f76 f sp.f80 sp.f81 sp.s2;let z2 <- sp.f65 sp.f71 sp.f77 f sp.f80 sp.f81 sp.s2;let e:=fun a b=>_i4 a b sp.f37 0 1 0 0 1 0;let d1 <- e x1 [{ lo:=aC 0,hi:=c,sl:=-1,off:=Mm2 }];let d2 <- e y1 x1;let d3 <- e z1 y1;let d4 <- e [{ lo:=aC 0,hi:=c,sl:=1,off:=aC 0 }] z1;let d6 <- e x2 [{ lo:=aC 0,hi:=f,sl:=-1,off:=_g Mm2 c }];let d7 <- e y2 x2;let d8 <- e z2 y2;let d9 <- e [{ lo:=aC 0,hi:=f,sl:=1,off:=c }] z2
 let g:List (Fin 13 × _SP) :=
  if sp.f51 then [(10,⟨aC 0,aC 1,0,aC 3⟩),(11,⟨aC 0,aC 1,0,aC (-2)⟩),(12,⟨aC 0,aC 1,0,aC (-1)⟩)]
  else [(10,⟨aC 0,aC 1,0,aC (-3)⟩),(11,⟨aC 0,aC 1,0,aC 2⟩),(12,⟨aC 0,aC 1,0,aC 1⟩)]
 some ([(0,⟨aC 0,c,-2,Mm2⟩)]++d1.map (1,·)++d2.map (2,·)++d3.map (3,·)++d4.map (4,·) ++
   [(5,⟨aC 0,f,-2,_g Mm2 (aSc 2 c)⟩)]++d6.map (6,·)++d7.map (7,·)++d8.map (8,·)++d9.map (9,·)++g)
def _q (sp:_S1):Bool :=
 let c:=sp.f13;let b:=sp.f14;let e:=_s c b;let MA:=_s (aSc 5 e) (aC 3)
 [0,1,2,3,4,5].all (fun i=>sp.f11.contains i)&&decide sp.f11.Nodup &&
 decide (1<=sp.hs)&&decide (sp.hs<=4) &&
 _a c 6 sp.f37 0 1 0 0 1 0&&decide (sp.f82%6=0)&&decide ((sp.r1%6).toNat=sp.f78) &&
 decide (sp.f78≠2)&&decide (sp.f78≠3) &&
 _a b 6 sp.f37 0 1 0 0 1 0&&decide (sp.f83%6=0)&&decide ((sp.r2%6).toNat=sp.f80) &&
 decide (sp.f80≠2)&&decide (sp.f80≠3) &&
 (_g (_s (sp.f1 5) (sp.f2 5)) (aC 1)==_g (_g MA (aC 1)) e) &&
 match sp.f7 with | none=>false | some tpcs=>_c0 (tpcs.map Prod.snd) (aC 1) sp.f37 0 1 0 0 1 0
def _c1 (f51:Bool) (L_H v:ℕ):Prop :=
 (f51=true∧(v=L_H∨v=L_H+1∨v=L_H+3)) ∨
 (f51=false∧(v=L_H-1∨v=L_H+1∨v=L_H+2))
noncomputable def _p (b M L_H e f:ℕ) (f51:Bool) (c g:ℕ->ℕ) (v:ℕ):ℕ :=
 if v < b then 0
 else if M-1 - b<=v∧v < M-1 then 1
 else if _c1 f51 L_H v then 2
 else if v=M-1 then 8
 else if v=f then 3+e
 else if c 0<=v∧v < c 0+g 0 then 3
 else if c 1<=v∧v < c 1+g 1 then 4
 else if c 2<=v∧v < c 2+g 2 then 5
 else if c 3<=v∧v < c 3+g 3 then 6
 else if c 4<=v∧v < c 4+g 4 then 7
 else 8
lemma _d6 {b M L_H f e:ℕ} {f51:Bool} {o r:ℕ->ℕ}
   (c:∀ i j,i < j->o i+r i<=o j)
   {n:Fin 6} {w:ℕ} (l:o n.1<=w) (g:w < o n.1+r n.1)
   (x:¬ w < b) (u:¬ (M-1 - b<=w∧w < M-1))
   (q:¬ _c1 f51 L_H w) (v:w≠M-1) (t:w≠e) :
   _p b M L_H f e f51 o r w=3+n.1:=by
 dsimp only[_p];rw[_IN x,_IN u,_IN q,_IN v,_IN t];fin_cases n<;>dsimp only at l g ⊢
 . rw[_IP ⟨l,g⟩]
 . rw[_IN (by have:=c 0 1 (by omega);omega),_IP ⟨l,g⟩]
 . rw[_IN (by have:=c 0 2 (by omega);omega),_IN (by have:=c 1 2 (by omega);omega),_IP ⟨l,g⟩]
 . rw[_IN (by have:=c 0 3 (by omega);omega),_IN (by have:=c 1 3 (by omega);omega),_IN (by have:=c 2 3 (by omega);omega),_IP ⟨l,g⟩]
 . rw[_IN (by have:=c 0 4 (by omega);omega),_IN (by have:=c 1 4 (by omega);omega),_IN (by have:=c 2 4 (by omega);omega),_IN (by have:=c 3 4 (by omega);omega),_IP ⟨l,g⟩]
 . rw[_IN (by have:=c 0 5 (by omega);omega),_IN (by have:=c 1 5 (by omega);omega),_IN (by have:=c 2 5 (by omega);omega),_IN (by have:=c 3 5 (by omega);omega),_IN (by have:=c 4 5 (by omega);omega)]
lemma _e9 {b M L_H l n f:ℕ} {f51 m1e:Bool} {o sz:ℕ->ℕ}
   (g:∀ i j,i < j->o i+sz i<=o j)
   (v1:∀ c,b<=o c)
   (q:∀ c,6<=sz c)
   (r:o 5+sz 5-1=M-1 - b)
   (hLH_rng:b+6<=L_H∧L_H+3+6<=M-1 - b)
   (z:b<=f∧f < M-1 - b∧L_H<=f∧f < L_H+3 ∧
     (f51=true->n=L_H+3)∧(f51=false->n=L_H-1) ∧
     ¬ _c1 f51 L_H f)
   (e:∀ (c:Fin 6) w,o c.1<=w->w < o c.1+sz c.1-(if c.1=5 then 1 else 0) ->
     ((c.1=l->w≠n)->¬ _c1 f51 L_H w)∧w≠f)
   (c:Fin 6) (md:Fin 3) (p:ℕ) (s:Fin 4)
   (u:sz c.1=p) (hp2':p%6=2->8<=p) (hp3':p%6=3->9<=p) :
   let ev:=fun j=>let v4:=_f p (o c.1) (M-1) (c.1==5) m1e md s j
     if c.1=l∧v4=n then f else v4
   (∀ j < p,ev j < M∧_p b M L_H l f f51 o sz (ev j)=3+c.1) ∧
   (∀ j1 < p,∀ j2 < p,ev j1=ev j2->j1=j2):=by
 intro ev
 have hhi_b:o c.1+p-(if c.1=5 then 1 else 0)<=M-1 - b:=by
   by_cases h5:c.1=5
   . rw[_IP h5,h5];rw[h5] at u;rw[<- u,r]
   . rw[_IN h5];have hm:=g c.1 5 (by omega);have h6:=q 5;rw[<- u];exact Nat.le_trans (m:=o 5+sz 5-1) (by omega) (Nat.le_of_eq r)
 constructor
 . intro j hj;have w0:=_f7 (L:=o c.1) (Mm1:=M-1) (isLast:=(c.1==5)) (f19:=m1e) (md:=md) (s:=s) hp2' hp3' hj;dsimp only[ev]
   by_cases y:c.1=l∧_f p (o c.1) (M-1) (c.1==5) m1e md s j=n
   . rw[_IP y];refine ⟨by omega,?_⟩;dsimp only[_p];rw[_IN (by omega),_IN (by omega),_IN z.2.2.2.2.2.2,_IN (by omega),_IP rfl,y.1]
   . rw[_IN y];rcases w0 with ⟨hf,v,x⟩ | ⟨ht,⟨v,x⟩ | v6⟩
     . have v8:c.1≠5:=fun h=>by simp[h] at hf
       have x':_f p (o c.1) (M-1) (c.1==5) m1e md s j < o c.1+sz c.1-(if c.1=5 then 1 else 0):=(by rw[_IN v8];omega);have ⟨v2,v3⟩:=e c _ v x'
       refine ⟨by omega,_d6 g v (by omega) (by have:=v1 c.1;omega) (by omega)
        (v2 (fun he v7=>y ⟨he,v7⟩)) (by omega) v3⟩
     . have v9:c.1=5:=_BE.mp ht;have x':_f p (o c.1) (M-1) (c.1==5) m1e md s j < o c.1+sz c.1-(if c.1=5 then 1 else 0):=(by rw[_IP v9];omega);have ⟨v2,v3⟩:=e c _ v x'
       refine ⟨by omega,_d6 g v (by omega) (by have:=v1 c.1;omega) (by omega)
        (v2 (fun he v7=>y ⟨he,v7⟩)) (by omega) v3⟩
     . have v9:c.1=5:=_BE.mp ht;refine ⟨by omega,?_⟩;dsimp only[_p];rw[v6];have v2:¬ _c1 f51 L_H (M-1):=(by dsimp only[_c1];cases f51<;>simp<;>omega);rw[_IN (by omega),_IN (by omega),_IN v2,_IP rfl];omega
 . intro j1 v j2 x v0
   have v5:o c.1+p-1<=M-1:=by
     by_cases h5:c.1=5
     . rw[h5] at u ⊢;omega
     . have:=g c.1 5 (by omega);have:=q 5;omega
   have t:∀ j < p,_f p (o c.1) (M-1) (c.1==5) m1e md s j≠f:=fun j hj=>by
     rcases _f7 (L:=o c.1) (Mm1:=M-1) (isLast:=(c.1==5)) (f19:=m1e) (md:=md) (s:=s) hp2' hp3' hj with ⟨hf,v',x'⟩ | ⟨ht,⟨v',x'⟩ | v6⟩
     . exact (e c _ v' (by rw[_IN (fun h=>by simp[h] at hf)];omega)).2
     . exact (e c _ v' (by rw[_IP (_BE.mp ht)];omega)).2
     . rw[v6];omega
   dsimp only[ev] at v0;split_ifs at v0 with ha hb
   . exact _f6 hp2' hp3' v5 v x (ha.2.trans hb.2.symm)
   . exact absurd v0.symm (t j2 x)
   . exact absurd v0 (t j1 v)
   . exact _f6 hp2' hp3' v5 v x v0
lemma _h5 {b p2 M l o n u r w:ℕ}
   (u4:l≠o∧l≠n∧l≠u∧l≠r∧l≠w ∧
       o≠n∧o≠u∧o≠r∧o≠w ∧
       n≠u∧n≠r∧n≠w ∧
       u≠r∧u≠w∧r≠w)
   {x1 y1 z1 x2 y2 z2:ℕ->ℕ}
   (u1:∀ j1 < b,∀ j2 < b,x1 j1=x1 j2->j1=j2)
   (w8:∀ j1 < b,∀ j2 < b,y1 j1=y1 j2->j1=j2)
   (w9:∀ j1 < b,∀ j2 < b,z1 j1=z1 j2->j1=j2)
   (u3:∀ j1 < p2,∀ j2 < p2,x2 j1=x2 j2->j1=j2)
   (u0:∀ j1 < p2,∀ j2 < p2,y2 j1=y2 j2->j1=j2)
   (w6:∀ j1 < p2,∀ j2 < p2,z2 j1=z2 j2->j1=j2)
   {y i2 x q2:ℕ} (hi1:y < b+p2) (w7:i2 < b+p2) (hq1:x < 5) (u2:q2 < 5)
   (hM:b+p2 < M-1)
   (c:(if x=0 then 0 else if x=1 then 1 else if y < b then (if x=2 then 3+l else if x=3 then 3+o else 3+n) else (if x=2 then 3+u else if x=3 then 3+r else 3+w)) =
        (if q2=0 then 0 else if q2=1 then 1 else if i2 < b then (if q2=2 then 3+l else if q2=3 then 3+o else 3+n) else (if q2=2 then 3+u else if q2=3 then 3+r else 3+w)))
   (g:(if x=0 then y else if x=1 then M-2 - y else if y < b then (if x=2 then x1 y else if x=3 then y1 y else z1 y) else (if x=2 then x2 (y-b) else if x=3 then y2 (y-b) else z2 (y-b))) =
       (if q2=0 then i2 else if q2=1 then M-2 - i2 else if i2 < b then (if q2=2 then x1 i2 else if q2=3 then y1 i2 else z1 i2) else (if q2=2 then x2 (i2-b) else if q2=3 then y2 (i2-b) else z2 (i2-b)))) :
   y=i2∧x=q2:=by
 have v9:∀ i q,i < b+p2->q < 5 ->
     let t:=if q=0 then 0 else if q=1 then 1 else if i < b then (if q=2 then 3+l else if q=3 then 3+o else 3+n) else (if q=2 then 3+u else if q=3 then 3+r else 3+w);let v:=if q=0 then i else if q=1 then M-2 - i else if i < b then (if q=2 then x1 i else if q=3 then y1 i else z1 i) else (if q=2 then x2 (i-b) else if q=3 then y2 (i-b) else z2 (i-b))
     (t=0->q=0∧v=i)∧(t=1->q=1∧v=M-2 - i) ∧
     (t=3+l->i < b∧q=2∧v=x1 i)∧(t=3+o->i < b∧q=3∧v=y1 i) ∧
     (t=3+n->i < b∧q=4∧v=z1 i)∧(t=3+u->¬ i < b∧q=2∧v=x2 (i-b)) ∧
     (t=3+r->¬ i < b∧q=3∧v=y2 (i-b))∧(t=3+w->¬ i < b∧q=4∧v=z2 (i-b)):=fun i q hi hq=>by
   rcases u4 with ⟨v6,w1,v0,w0,v2,w4,v7,v1,v5,v8,w2,w3,v4,v3,w5⟩;intro t v;rcases (show q=0∨q=1∨q=2∨q=3∨q=4 by omega) with rfl | rfl | rfl | rfl | rfl
   . have ht:t=0:=(by dsimp only[t];rw[_IP rfl]);have f:v=i:=(by dsimp only[v];rw[_IP rfl]);rw[ht,f];exact ⟨fun _=>⟨rfl,rfl⟩,fun h=>absurd h (by decide),fun h=>absurd h (Nat.ne_of_lt (by omega)),fun h=>absurd h (Nat.ne_of_lt (by omega)),fun h=>absurd h (Nat.ne_of_lt (by omega)),fun h=>absurd h (Nat.ne_of_lt (by omega)),fun h=>absurd h (Nat.ne_of_lt (by omega)),fun h=>absurd h (Nat.ne_of_lt (by omega))⟩
   . have ht:t=1:=(by dsimp only[t];rw[_IN (by decide),_IP rfl]);have f:v=M-2 - i:=(by dsimp only[v];rw[_IN (by decide),_IP rfl]);rw[ht,f];exact ⟨fun h=>absurd h (by decide),fun _=>⟨rfl,rfl⟩,fun h=>absurd h (Nat.ne_of_lt (by omega)),fun h=>absurd h (Nat.ne_of_lt (by omega)),fun h=>absurd h (Nat.ne_of_lt (by omega)),fun h=>absurd h (Nat.ne_of_lt (by omega)),fun h=>absurd h (Nat.ne_of_lt (by omega)),fun h=>absurd h (Nat.ne_of_lt (by omega))⟩
   . by_cases e:i < b
     . have ht:t=3+l:=(by dsimp only[t];rw[_IN (by decide),_IN (by decide),_IP e,_IP rfl]);have f:v=x1 i:=(by dsimp only[v];rw[_IN (by decide),_IN (by decide),_IP e,_IP rfl]);rw[ht,f];exact ⟨fun h=>absurd h (Nat.ne_of_gt (by omega)),fun h=>absurd h (Nat.ne_of_gt (by omega)),fun _=>⟨e,rfl,rfl⟩,fun h=>absurd (Nat.add_left_cancel h) v6,fun h=>absurd (Nat.add_left_cancel h) w1,fun h=>absurd (Nat.add_left_cancel h) v0,fun h=>absurd (Nat.add_left_cancel h) w0,fun h=>absurd (Nat.add_left_cancel h) v2⟩
     . have ht:t=3+u:=(by dsimp only[t];rw[_IN (by decide),_IN (by decide),_IN e,_IP rfl]);have f:v=x2 (i-b):=(by dsimp only[v];rw[_IN (by decide),_IN (by decide),_IN e,_IP rfl]);rw[ht,f];exact ⟨fun h=>absurd h (Nat.ne_of_gt (by omega)),fun h=>absurd h (Nat.ne_of_gt (by omega)),fun h=>absurd (Nat.add_left_cancel h).symm v0,fun h=>absurd (Nat.add_left_cancel h).symm v7,fun h=>absurd (Nat.add_left_cancel h).symm v8,fun _=>⟨e,rfl,rfl⟩,fun h=>absurd (Nat.add_left_cancel h) v4,fun h=>absurd (Nat.add_left_cancel h) v3⟩
   . by_cases e:i < b
     . have ht:t=3+o:=(by dsimp only[t];rw[_IN (by decide),_IN (by decide),_IP e,_IN (by decide),_IP rfl]);have f:v=y1 i:=(by dsimp only[v];rw[_IN (by decide),_IN (by decide),_IP e,_IN (by decide),_IP rfl]);rw[ht,f];exact ⟨fun h=>absurd h (Nat.ne_of_gt (by omega)),fun h=>absurd h (Nat.ne_of_gt (by omega)),fun h=>absurd (Nat.add_left_cancel h).symm v6,fun _=>⟨e,rfl,rfl⟩,fun h=>absurd (Nat.add_left_cancel h) w4,fun h=>absurd (Nat.add_left_cancel h) v7,fun h=>absurd (Nat.add_left_cancel h) v1,fun h=>absurd (Nat.add_left_cancel h) v5⟩
     . have ht:t=3+r:=(by dsimp only[t];rw[_IN (by decide),_IN (by decide),_IN e,_IN (by decide),_IP rfl]);have f:v=y2 (i-b):=(by dsimp only[v];rw[_IN (by decide),_IN (by decide),_IN e,_IN (by decide),_IP rfl]);rw[ht,f];exact ⟨fun h=>absurd h (Nat.ne_of_gt (by omega)),fun h=>absurd h (Nat.ne_of_gt (by omega)),fun h=>absurd (Nat.add_left_cancel h).symm w0,fun h=>absurd (Nat.add_left_cancel h).symm v1,fun h=>absurd (Nat.add_left_cancel h).symm w2,fun h=>absurd (Nat.add_left_cancel h).symm v4,fun _=>⟨e,rfl,rfl⟩,fun h=>absurd (Nat.add_left_cancel h) w5⟩
   . by_cases e:i < b
     . have ht:t=3+n:=(by dsimp only[t];rw[_IN (by decide),_IN (by decide),_IP e,_IN (by decide),_IN (by decide)]);have f:v=z1 i:=(by dsimp only[v];rw[_IN (by decide),_IN (by decide),_IP e,_IN (by decide),_IN (by decide)]);rw[ht,f];exact ⟨fun h=>absurd h (Nat.ne_of_gt (by omega)),fun h=>absurd h (Nat.ne_of_gt (by omega)),fun h=>absurd (Nat.add_left_cancel h).symm w1,fun h=>absurd (Nat.add_left_cancel h).symm w4,fun _=>⟨e,rfl,rfl⟩,fun h=>absurd (Nat.add_left_cancel h) v8,fun h=>absurd (Nat.add_left_cancel h) w2,fun h=>absurd (Nat.add_left_cancel h) w3⟩
     . have ht:t=3+w:=(by dsimp only[t];rw[_IN (by decide),_IN (by decide),_IN e,_IN (by decide),_IN (by decide)]);have f:v=z2 (i-b):=(by dsimp only[v];rw[_IN (by decide),_IN (by decide),_IN e,_IN (by decide),_IN (by decide)]);rw[ht,f];exact ⟨fun h=>absurd h (Nat.ne_of_gt (by omega)),fun h=>absurd h (Nat.ne_of_gt (by omega)),fun h=>absurd (Nat.add_left_cancel h).symm v2,fun h=>absurd (Nat.add_left_cancel h).symm v5,fun h=>absurd (Nat.add_left_cancel h).symm w3,fun h=>absurd (Nat.add_left_cancel h).symm v3,fun h=>absurd (Nat.add_left_cancel h).symm w5,fun _=>⟨e,rfl,rfl⟩⟩
 have z:=v9 i2 q2 w7 u2;rcases (show x=0∨x=1∨x=2∨x=3∨x=4 by omega) with rfl | rfl | rfl | rfl | rfl
 . simp only[↓reduceIte] at c g;have ⟨hq',f'⟩:=z.1 c.symm;exact ⟨by omega,hq'.symm⟩
 . simp only[Nat.reduceEqDiff,↓reduceIte] at c g;have ⟨hq',f'⟩:=z.2.1 c.symm;exact ⟨by omega,hq'.symm⟩
 . by_cases h1:y < b<;>simp only[Nat.reduceEqDiff,h1,↓reduceIte] at c g
   . have ⟨h2,hq',f'⟩:=z.2.2.1 c.symm;exact ⟨u1 y h1 i2 h2 (g.trans f'),hq'.symm⟩
   . have ⟨h2,hq',f'⟩:=z.2.2.2.2.2.1 c.symm;have:=u3 _ (by omega) _ (by omega) (g.trans f');exact ⟨by omega,hq'.symm⟩
 . by_cases h1:y < b<;>simp only[Nat.reduceEqDiff,h1,↓reduceIte] at c g
   . have ⟨h2,hq',f'⟩:=z.2.2.2.1 c.symm;exact ⟨w8 y h1 i2 h2 (g.trans f'),hq'.symm⟩
   . have ⟨h2,hq',f'⟩:=z.2.2.2.2.2.2.1 c.symm;have:=u0 _ (by omega) _ (by omega) (g.trans f');exact ⟨by omega,hq'.symm⟩
 . by_cases h1:y < b<;>simp only[Nat.reduceEqDiff,h1,↓reduceIte] at c g
   . have ⟨h2,hq',f'⟩:=z.2.2.2.2.1 c.symm;exact ⟨w9 y h1 i2 h2 (g.trans f'),hq'.symm⟩
   . have ⟨h2,hq',f'⟩:=z.2.2.2.2.2.2.2 c.symm;have:=w6 _ (by omega) _ (by omega) (g.trans f');exact ⟨by omega,hq'.symm⟩
set_option maxHeartbeats 1600000 in
lemma _a8 (sp:_S1) (k:ℤ) (hk:sp.f37<=k)
   (q8:_q sp=true) :
   _SU [3] (List.replicate (sp.f13.eval k 0+sp.f14.eval k 0).toNat 5):=by
 have hq:(0:ℤ) < 1:=(by omega);have u8:(0:ℤ)*k+0<=1*0:=(by omega);have u9:(1:ℤ)*0<=0*k+0:=(by omega);dsimp only[_q] at q8
 cases v1:sp.f7 with | none=>rw[v1] at q8;simp at q8 | some tpcs =>
 rw[v1] at q8;simp only[_A,_BE,_D] at q8;rcases q8 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,y0⟩,hhs1⟩,hhs4⟩,z5⟩,vw7⟩,vw6⟩,y5⟩,q0⟩,z6⟩,vw5⟩,vw4⟩,y7⟩,y9⟩,vy4⟩,u2⟩;have hp1_ge:=_c hq hq hk u8 u9 z5;have hp2_ge:=_c hq hq hk u8 u9 z6;let p1:=(sp.f13.eval k 0).toNat;let p2:=(sp.f14.eval k 0).toNat;let b:=p1+p2;let M:=5*b+3;have r:sp.f13.eval k 0=(p1:ℤ):=(_TN (by omega)).symm;have z:sp.f14.eval k 0=(p2:ℤ):=(_TN (by omega)).symm;rw[show (sp.f13.eval k 0+sp.f14.eval k 0).toNat=b by omega]
 have u0:p1%6=sp.f78:=by
   have:(p1:ℤ)=sp.r1+6*((sp.f82/6)*k):=by
     have h1:(p1:ℤ)=sp.r1+sp.f82*k:=(by rw[<- r];simp[_S1.f13,_A3.eval]);rw[h1,<- mul_assoc,show 6*(sp.f82/6)=sp.f82 by omega]
   omega
 have u1:p2%6=sp.f80:=by
   have:(p2:ℤ)=sp.r2+6*((sp.f83/6)*k):=by
     have h1:(p2:ℤ)=sp.r2+sp.f83*k:=(by rw[<- z];simp[_S1.f14,_A3.eval]);rw[h1,<- mul_assoc,show 6*(sp.f83/6)=sp.f83 by omega]
   omega
 have q1:p1%6=2->8<=p1:=fun h=>by omega
 have q6:p1%6=3->9<=p1:=fun h=>by omega
 have q2:p2%6=2->8<=p2:=fun h=>by omega
 have q5:p2%6=3->9<=p2:=fun h=>by omega
 let sz:ℕ->ℕ:=fun t=>((sp.f2 t).eval k 0).toNat;let st:ℕ->ℕ:=fun t=>((sp.f1 t).eval k 0).toNat;let L_H:ℕ:=(sp.f17.eval k 0).toNat
 have v4:∀ t,(sp.f2 t).eval k 0=(sz t:ℤ):=fun t=>by dsimp only[sz,_S1.f2];split_ifs<;>omega
 have v8:∀ t,6<=sz t:=fun t=>by have:=v4 t;dsimp only[_S1.f2] at this;split_ifs at this<;>omega
 have w4:∀ t,(b:ℤ)<=(sp.f1 t).eval k 0:=by
   intro t;induction t with
   | zero=>dsimp only[_S1.f1];split_ifs<;>simp only[_A3.f29,_A3.f28,r,z]<;>omega
   | succ n ih=>dsimp only[_S1.f1];have:=v4 n;split_ifs<;>simp only[_A3.f29,_A3.f28]<;>omega
 have v7:∀ t,(sp.f1 t).eval k 0=(st t:ℤ):=fun t=>(_TN (by have:=w4 t;omega)).symm
 have w0:∀ n,st (n+1)=st n+sz n+(if sp.hs=n+1 then 3 else 0):=fun n=>by
   have h1:=v7 (n+1);have h2:=v7 n;have h3:=v4 n;dsimp only[_S1.f1] at h1
   by_cases he:sp.hs=n+1
   . rw[_IP (_BE.mpr he)] at h1;simp only[_A3.f29,_A3.f28] at h1;rw[_IP he];omega
   . rw[_IN (fun h=>he (_BE.mp h))] at h1;simp only[_A3.f29] at h1;rw[_IN he];omega
 have k6:sp.f17.eval k 0=(L_H:ℤ)∧L_H=st (sp.hs-1)+sz (sp.hs-1):=by
   have h1:sp.f17.eval k 0=(st (sp.hs-1)+sz (sp.hs-1):ℤ):=by
     dsimp only[_S1.f17];rw[_IN (fun h=>by have:=_BE.mp h;omega)];simp only[_A3.f29,v7,v4]
   exact ⟨(_TN (by omega)).symm,by dsimp only[L_H];omega⟩
 have z0:st sp.hs=L_H+3:=(by have h:=w0 (sp.hs-1);rw[show sp.hs-1+1=sp.hs by omega,_IP rfl] at h;omega)
 have vv7:st 5+sz 5-1=M-1 - b:=by
   have hv:=_CA (fun a=>a.eval k 0) vy4;simp only[_A3.f29,_A3.f30,_A3.f32,_A3.f28,v7,v4,r,z] at hv;omega
 have v2:∀ i j,i < j->st i+sz i<=st j:=by
   intro i j j4;induction j with | zero=>omega | succ n ih =>
   have hn:=w0 n;by_cases he:i=n;subst he;split_ifs at hn<;>omega;have:=ih (by omega);omega
 let v9:ℕ:=if sp.f51 then L_H+3 else L_H-1;let v0:ℕ:=if sp.f51 then L_H+2 else L_H
 have u3:sp.f8.eval k 0=(v9:ℤ):=by
   have:=w4 (sp.hs-1);have:=v8 (sp.hs-1);dsimp only[_S1.f8,v9]
   cases sp.f51<;>simp only[_F,↓reduceIte,_A3.f29,_A3.f30,_A3.f28,k6.1]<;>omega
 have p4:sp.f8.eval k 0+sp.f9=(v0:ℤ):=by
   have:=w4 (sp.hs-1);have:=v8 (sp.hs-1);dsimp only[_S1.f9,v0];rw[u3];dsimp only[v9]
   cases sp.f51<;>simp only[_F,↓reduceIte]<;>omega
 let o:Fin 6->Fin 3->ℕ->Fin 4->ℕ->ℕ:=fun t md p s j =>
   let vu2:=_f p (st t.1) (M-1) (t.1==5) sp.m1e md s j
   if t.1=sp.f10∧vu2=v9 then v0 else vu2
 have u7:sp.f66.1≠sp.f67.1∧sp.f66.1≠sp.f68.1∧sp.f66.1≠sp.f69.1∧sp.f66.1≠sp.f70.1∧sp.f66.1≠sp.f71.1 ∧
            sp.f67.1≠sp.f68.1∧sp.f67.1≠sp.f69.1∧sp.f67.1≠sp.f70.1∧sp.f67.1≠sp.f71.1 ∧
            sp.f68.1≠sp.f69.1∧sp.f68.1≠sp.f70.1∧sp.f68.1≠sp.f71.1 ∧
            sp.f69.1≠sp.f70.1∧sp.f69.1≠sp.f71.1∧sp.f70.1≠sp.f71.1:=by
   simp only[_S1.f11,List.nodup_cons,List.mem_cons,_MN,or_false,not_or] at y0;rcases y0 with ⟨⟨h1,h2,h3,h4,h5⟩,⟨h6,h7,h8,h9⟩,⟨h10,h11,h12⟩,⟨h13,h14⟩,h15,_⟩;exact ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩
 have v5:∀ t:Fin 6,t ∈ [sp.f66,sp.f67,sp.f68]->sz t.1=p1:=fun t hm=>by
   have h:=v4 t.1;dsimp only[_S1.f2] at h
   rcases List.mem_cons.mp hm with rfl | hm<;>[skip;rcases List.mem_cons.mp hm with rfl | hm] <;>
     try (rcases List.mem_singleton.mp hm with rfl)
   all_goals simp only[_BS,Bool.true_or,Bool.or_true,↓reduceIte,r] at h;omega
 have v6:∀ t:Fin 6,t ∈ [sp.f69,sp.f70,sp.f71]->sz t.1=p2:=fun t hm=>by
   have h:=v4 t.1;dsimp only[_S1.f2] at h
   have p6:t.1≠sp.f66.1∧t.1≠sp.f67.1∧t.1≠sp.f68.1:=by
     rcases List.mem_cons.mp hm with rfl | hm<;>[exact ⟨u7.2.2.1.symm,u7.2.2.2.2.2.2.1.symm,u7.2.2.2.2.2.2.2.2.2.1.symm⟩;
       rcases List.mem_cons.mp hm with rfl | hm]
     . exact ⟨u7.2.2.2.1.symm,u7.2.2.2.2.2.2.2.1.symm,u7.2.2.2.2.2.2.2.2.2.2.1.symm⟩
     . rcases List.mem_singleton.mp hm with rfl;exact ⟨u7.2.2.2.2.1.symm,u7.2.2.2.2.2.2.2.2.1.symm,u7.2.2.2.2.2.2.2.2.2.2.2.1.symm⟩
   rw[_IN (by simp[p6.1,p6.2.1,p6.2.2]),z] at h;omega
 have vw1:∀ t,b<=st t:=fun t=>by have:=w4 t;have:=v7 t;omega
 have p7:(sp.f51=true->v9=L_H+3∧v0=L_H+2) ∧
     (sp.f51=false->v9=L_H-1∧v0=L_H):=by
   dsimp only[v0,v9];cases sp.f51<;>simp
 clear_value st sz L_H v9 v0
 have vv9:b+6<=L_H∧L_H+3+6<=M-1 - b:=by
   have h1:=vw1 (sp.hs-1);have h2:=v8 (sp.hs-1);have h3:=v2 sp.hs 5 (by omega);have h4:=v8 sp.hs;have h5:=v8 5;have h6:=k6.2;clear v1 u2 y0 z5 vw7 vw6 y5 q0 z6 vw5 vw4 y7 y9 vy4 u7 v5 v6 w0 w4 v7 v4 u3 p4;omega
 have q4:b<=v0∧v0 < M-1 - b∧L_H<=v0∧v0 < L_H+3 ∧
     (sp.f51=true->v9=L_H+3)∧(sp.f51=false->v9=L_H-1) ∧
     ¬ ((sp.f51=true∧(v0=L_H∨v0=L_H+1∨v0=L_H+3)) ∨
        (sp.f51=false∧(v0=L_H-1∨v0=L_H+1∨v0=L_H+2))):=by
   cases v3:sp.f51
   . have ⟨h1,h2⟩:=p7.2 v3;rw[h1,h2];refine ⟨by omega,by omega,by omega,by omega,fun h=>Bool.noConfusion h,fun _=>rfl,?_⟩;simp;omega
   . have ⟨h1,h2⟩:=p7.1 v3;rw[h1,h2];refine ⟨by omega,by omega,by omega,by omega,fun _=>rfl,fun h=>Bool.noConfusion h,?_⟩;simp
 let vy5:ℕ->Prop:=_c1 sp.f51 L_H;let w1:ℕ->ℕ:=_p b M L_H sp.f10 v0 sp.f51 st sz
 have w3:∀ (t:Fin 6) w,st t.1<=w->w < st t.1+sz t.1-(if t.1=5 then 1 else 0) ->
     (t.1 < sp.hs->w < L_H)∧(sp.hs<=t.1->L_H+3<=w) ∧
     ((t.1=sp.f10->w≠v9)->¬ vy5 w)∧w≠v0:=by
   intro t w hw1 hw2
   have vv3:t.1 < sp.hs->w < L_H:=fun j4=>by
     have:st t.1+sz t.1<=L_H:=by
       by_cases he:t.1=sp.hs-1;rw[he];omega;have:=v2 t.1 (sp.hs-1) (by omega);omega
     rw[_IN (by omega)] at hw2;omega
   have vv5:sp.hs<=t.1->L_H+3<=w:=fun hge=>by
     have:L_H+3<=st t.1:=by
       by_cases he:t.1=sp.hs;rw[he];omega;have:=v2 sp.hs t.1 (by omega);omega
     omega
   have hdisj:w < L_H∨L_H+3<=w:=by by_cases j4:t.1 < sp.hs;exact Or.inl (vv3 j4);exact Or.inr (vv5 (by omega))
   refine ⟨vv3,vv5,fun p6 hc3=>?_,by omega⟩;dsimp only[vy5,_c1] at hc3;rcases hc3 with ⟨hT,rfl | rfl | rfl⟩ | ⟨hF,rfl | rfl | rfl⟩<;>try omega
   . have:t.1=sp.hs:=by
       by_cases j4:t.1 < sp.hs;have:=vv3 j4;omega
       by_cases hgt:sp.hs < t.1;have:=v2 sp.hs t.1 hgt;have:=v8 sp.hs;omega;omega
     exact p6 (by simp[_S1.f10,hT,this]) (by have:=q4.2.2.2.2.1 hT;omega)
   . have:t.1=sp.hs-1:=by
       by_cases j4:t.1 < sp.hs-1;have:=v2 t.1 (sp.hs-1) j4;have:=v8 (sp.hs-1);rw[_IN (by omega)] at hw2;omega
       by_cases hgt:sp.hs-1 < t.1;have:=vv5 (by omega);omega;omega
     exact p6 (by simp[_S1.f10,hF,this]) (by have:=q4.2.2.2.2.2.1 hF;omega)
 have l:∀ (t:Fin 6) (md:Fin 3) (p:ℕ) (s:Fin 4),
     sz t.1=p->(p%6=2->8<=p)->(p%6=3->9<=p) ->
     (∀ j < p,o t md p s j < M∧w1 (o t md p s j)=3+t.1) ∧
     (∀ j1 < p,∀ j2 < p,o t md p s j1=o t md p s j2->j1=j2) :=
   fun t md p s vz5 hp2' hp3' =>
     _e9 v2 vw1 v8 vv7 vv9 q4
       (fun t' w h1 h2=>⟨(w3 t' w h1 h2).2.2.1,(w3 t' w h1 h2).2.2.2⟩)
       t md p s vz5 hp2' hp3'
 have u:∀ (t:Fin 6) (md:Fin 3) (pA:_A3) (r6 r12 p:ℕ) (s:Fin 4) (out:List _SP),
     pA.eval k 0=(p:ℤ)->p%6=r6->r6≠2->r6≠3->sp.f65 t md pA r6 r12 s=some out ->
     _b6 out k 0 p (fun j=>(o t md p s j:ℤ)):=by
   intro t md pA r6 r12 p s out hpA vj0 hr6_2 hr6_3 u4
   have vz0:(_g (_s (aSc 5 (_s sp.f13 sp.f14)) (aC 3)) (aC 1)).eval k 0=((M-1:ℕ):ℤ):=by
     simp only[_A3.f30,_A3.f29,_A3.f32,_A3.f28,r,z];omega
   simp only[_S1.f65,bind,Option.bind] at u4
   cases hraw:_c4 (t.1==5) sp.m1e md pA r6 r12 s (sp.f1 t.1) _ sp.f37 0 1 0 0 1 0 with
   | none=>rw[hraw] at u4;cases u4
   | some raw =>
     rw[hraw] at u4;dsimp only at u4;have hrc:=_g3 hq hq hk u8 u9 hpA (v7 t.1) vz0 vj0 (fun h=>by omega) (fun h=>by omega) (fun h=>by omega) hraw
     by_cases y6:(t.1==sp.f10)=true
     . rw[_IP y6] at u4;have z3':=_d7 hk hrc u4;intro j hj;rcases z3' j hj with ⟨q,hqm,hq0,vv2,vw3,vv8⟩;refine ⟨q,hqm,hq0,vv2,vw3,?_⟩;rw[<- vv8];dsimp only[o];rw[p4,u3]
       by_cases he:_f p (st t.1) (M-1) (t.1==5) sp.m1e md s j=v9
       . rw[_IP ⟨_BE.mp y6,he⟩,_IP (by omega)]
       . rw[_IN (by omega),_IN (by omega)]
     . rw[_IN y6] at u4;cases u4;intro j hj;rcases hrc j hj with ⟨q,hqm,hq0,vv2,vw3,vv8⟩;exact ⟨q,hqm,hq0,vv2,vw3,by dsimp only[o];rw[_IN (fun h=>y6 (_BE.mpr h.1))];exact vv8⟩
 simp only[_c0,_A,_AL] at u2
 have w2:∀ tp ∈ tpcs,0<=tp.2.lo.eval k 0∧1<=tp.2.hi.eval k 0-tp.2.lo.eval k 0 ∧
     (tp.2.f0.f35 k 0).f22∧(tp.2.f0.f35 k 0).f34 1:=fun tp p5 =>
   _e0 hq hq hk u8 u9 (by simp[_A3.f28]) (u2.1 tp.2 (_MM.mpr ⟨tp,p5,rfl⟩))
 let e:=tpcs.map (fun tp=>(tp.1,tp.2.f0.f35 k 0))
 have y8:(e.map Prod.snd).Pairwise _AP2.f23:=by
   simpa[e,List.map_map,Function.comp_def] using _b4 hq hq hk u8 u9
     (fun q hqm=>by rcases _MM.mp hqm with ⟨tp,p5,rfl⟩;exact ⟨(w2 tp p5).1,(w2 tp p5).2.1⟩) u2.2
 let ks':List ℕ:=[3]++List.replicate b 5;have hsum':ks'.sum=M:=(by simp[ks',M];omega);let x1:=o sp.f66 sp.f72 p1 sp.s1;let y1:=o sp.f67 sp.f73 p1 sp.s1;let z1:=o sp.f68 sp.f74 p1 sp.s1;let x2:=o sp.f69 sp.f75 p2 sp.s2;let y2:=o sp.f70 sp.f76 p2 sp.s2;let z2:=o sp.f71 sp.f77 p2 sp.s2;have k5:=l sp.f66 sp.f72 p1 sp.s1 (v5 _ (by simp)) q1 q6;have j6:=l sp.f67 sp.f73 p1 sp.s1 (v5 _ (by simp)) q1 q6;have j9:=l sp.f68 sp.f74 p1 sp.s1 (v5 _ (by simp)) q1 q6;have k3:=l sp.f69 sp.f75 p2 sp.s2 (v6 _ (by simp)) q2 q5;have j0:=l sp.f70 sp.f76 p2 sp.s2 (v6 _ (by simp)) q2 q5;have z9:=l sp.f71 sp.f77 p2 sp.s2 (v6 _ (by simp)) q2 q5
 let g:Vert ks'->ℕ:=fun v =>
   if v.1.1=0 then
     if sp.f51 then (if v.2.1=0 then L_H else if v.2.1=1 then L_H+3 else L_H+1)
     else (if v.2.1=0 then L_H+2 else if v.2.1=1 then L_H-1 else L_H+1)
   else let i:=v.1.1-1
     if v.2.1=0 then i else if v.2.1=1 then M-2 - i
     else if i < p1 then (if v.2.1=2 then x1 i else if v.2.1=3 then y1 i else z1 i)
     else (if v.2.1=2 then x2 (i-p1) else if v.2.1=3 then y2 (i-p1) else z2 (i-p1))
 let k8:Vert ks'->ℕ:=fun v =>
   if v.1.1=0 then 2
   else if v.2.1=0 then 0 else if v.2.1=1 then 1
   else if v.1.1-1 < p1 then (if v.2.1=2 then 3+sp.f66.1 else if v.2.1=3 then 3+sp.f67.1 else 3+sp.f68.1)
   else (if v.2.1=2 then 3+sp.f69.1 else if v.2.1=3 then 3+sp.f70.1 else 3+sp.f71.1)
 have p3:∀ c:Fin ks'.length,c.1=0->ks'[c]=3:=fun c hc=>by simp only[_G,ks',hc];rfl
 have k9:∀ c:Fin ks'.length,c.1≠0->ks'[c]=5:=fun c hc=>by
   simp only[_G,ks'];rw[_GR (by simp;omega),_GE]
 have u6:∀ v:Vert ks',g v < M:=fun v=>by
   clear v1 u2 w2 y8 u u7 w3 l v5 v6 v2 w0 w4 v7 v4 z0 r z u0 u1;have j8:=v.1.2;simp only[ks',_LA,_LS,_LR] at j8;dsimp only[g]
   by_cases h0:v.1.1=0
   . rw[_IP h0];by_cases v3:sp.f51=true
     . rw[_IP v3];split_ifs<;>omega
     . rw[_IN v3];split_ifs<;>omega
   . rw[_IN h0];split_ifs with _ _ hp
     . omega
     . omega
     . exact (k5.1 _ hp).1
     . exact (j6.1 _ hp).1
     . exact (j9.1 _ hp).1
     . exact (k3.1 _ (by omega)).1
     . exact (j0.1 _ (by omega)).1
     . exact (z9.1 _ (by omega)).1
 have z8:∀ v:Vert ks',w1 (g v)=k8 v:=fun v=>by
   clear v1 u2 w2 y8 u u7 w3 l v5 v6 v2 w0 w4 v7 v4 z0 r z u0 u1 u6;have j8:=v.1.2;simp only[ks',_LA,_LS,_LR] at j8;dsimp only[g,k8]
   by_cases h0:v.1.1=0
   . rw[_IP h0,_IP h0];by_cases v3:sp.f51=true
     . rw[_IP v3];split_ifs<;>(dsimp only[w1,_p];rw[_IN (by omega),_IN (by omega),_IP (by simp[_c1,v3])])
     . have vq6:sp.f51=false:=Bool.eq_false_iff.mpr v3;rw[_IN v3];split_ifs<;>(dsimp only[w1,_p];rw[_IN (by omega),_IN (by omega),_IP (by simp[_c1,vq6])])
   . rw[_IN h0,_IN h0];by_cases p0:v.2.1=0
     . rw[_IP p0,_IP p0];dsimp only[w1,_p];rw[_IP (by omega)]
     . rw[_IN p0,_IN p0];by_cases p1':v.2.1=1
       . rw[_IP p1',_IP p1'];dsimp only[w1,_p];rw[_IN (by omega),_IP (by omega)]
       . rw[_IN p1',_IN p1'];by_cases hp:v.1.1-1 < p1
         . rw[_IP hp,_IP hp];split_ifs
           . exact (k5.1 _ hp).2
           . exact (j6.1 _ hp).2
           . exact (j9.1 _ hp).2
         . rw[_IN hp,_IN hp];split_ifs
           . exact (k3.1 _ (by omega)).2
           . exact (j0.1 _ (by omega)).2
           . exact (z9.1 _ (by omega)).2
 have j3:_IJ g:=by
   refine _i2 g k8 w1 z8 ?_;clear v1 u2 w2 y8 u w3 l v5 v6 v2 w0 w4 v7 v4 z0 r z u0 u1 u6 z8;intro w5 w6 q7 z4;have j8:=w5.1.2;have k0:=w6.1.2;have vq0:=w5.2.2;have vy6:=w6.2.2;simp only[ks',_LA,_LS,_LR] at j8 k0;dsimp only[k8] at q7;dsimp only[g] at z4
   by_cases h1:w5.1.1=0<;>by_cases h2:w6.1.1=0
   . rw[_IP h1,_IP h2] at z4;have hl1:=p3 w5.1 h1;have hl2:=p3 w6.1 h2;simp only[_G] at vq0 vy6 hl1 hl2
     by_cases v3:sp.f51=true
     . rw[_IP v3,_IP v3] at z4;split_ifs at z4<;>exact _d9 (by omega) (by omega)
     . rw[_IN v3,_IN v3] at z4;split_ifs at z4<;>exact _d9 (by omega) (by omega)
   . rw[_IP h1,_IN h2] at q7;split_ifs at q7<;>omega
   . rw[_IN h1,_IP h2] at q7;split_ifs at q7<;>omega
   . rw[_IN h1,_IN h2] at z4 q7;have hl1:=k9 w5.1 h1;have hl2:=k9 w6.1 h2;simp only[_G] at vq0 vy6 hl1 hl2
     have ⟨hi,hq'⟩:=_h5 u7 k5.2 j6.2 j9.2 k3.2 j0.2 z9.2
       (show w5.1.1-1 < p1+p2 by omega) (show w6.1.1-1 < p1+p2 by omega)
       (show w5.2.1 < 5 by omega) (show w6.2.1 < 5 by omega) (show p1+p2 < M-1 by omega) q7 z4
     exact _d9 (by omega) hq'
 have z7:∀ v:Vert ks',∃ (x:Fin e.length) (j:ℕ),
     (e[x]).2.lo<=j∧j < (e[x]).2.hi ∧
     ((g (next v):ℤ)-g v)=(e[x]).2.sl*(j:ℤ)+(e[x]).2.off ∧
     (v.1.1=0->(e[x]).1.1=10+v.2.1∧j=0) ∧
     (v.1.1≠0->v.1.1-1 < p1->(e[x]).1.1=v.2.1∧j=v.1.1-1) ∧
     (v.1.1≠0->¬ v.1.1-1 < p1->(e[x]).1.1=5+v.2.1∧j=v.1.1-1 - p1):=by
   simp only[_S1.f7,bind,Option.bind] at v1;rcases Option.bind_eq_some_iff.mp v1 with ⟨x1P,vz7,v1⟩;rcases Option.bind_eq_some_iff.mp v1 with ⟨y1P,vz9,v1⟩;rcases Option.bind_eq_some_iff.mp v1 with ⟨z1P,vz4,v1⟩;rcases Option.bind_eq_some_iff.mp v1 with ⟨x2P,vz2,v1⟩;rcases Option.bind_eq_some_iff.mp v1 with ⟨y2P,vq7,v1⟩;rcases Option.bind_eq_some_iff.mp v1 with ⟨z2P,vz8,v1⟩;rcases Option.bind_eq_some_iff.mp v1 with ⟨d1,hd1,v1⟩;rcases Option.bind_eq_some_iff.mp v1 with ⟨d2,hd2,v1⟩;rcases Option.bind_eq_some_iff.mp v1 with ⟨d3,hd3,v1⟩;rcases Option.bind_eq_some_iff.mp v1 with ⟨d4,hd4,v1⟩;rcases Option.bind_eq_some_iff.mp v1 with ⟨d6,hd6,v1⟩;rcases Option.bind_eq_some_iff.mp v1 with ⟨d7,hd7,v1⟩;rcases Option.bind_eq_some_iff.mp v1 with ⟨d8,hd8,v1⟩;rcases Option.bind_eq_some_iff.mp v1 with ⟨d9,hd9,v1⟩;have y:=Option.some.inj v1;let Mm2:=_g (_s (aSc 5 (_s sp.f13 sp.f14)) (aC 3)) (aC 2);have u5:Mm2.eval k 0=((M-2:ℕ):ℤ):=(by simp only[Mm2,_A3.f30,_A3.f29,_A3.f32,_A3.f28,r,z];omega);have vy1:=u sp.f66 sp.f72 sp.f13 sp.f78 sp.f79 p1 sp.s1 x1P r u0 y5 q0 vz7;have vu4:=u sp.f67 sp.f73 sp.f13 sp.f78 sp.f79 p1 sp.s1 y1P r u0 y5 q0 vz9;have vu1:=u sp.f68 sp.f74 sp.f13 sp.f78 sp.f79 p1 sp.s1 z1P r u0 y5 q0 vz4;have vu5:=u sp.f69 sp.f75 sp.f14 sp.f80 sp.f81 p2 sp.s2 x2P z u1 y7 y9 vz2;have vu8:=u sp.f70 sp.f76 sp.f14 sp.f80 sp.f81 p2 sp.s2 y2P z u1 y7 y9 vq7;have vy2:=u sp.f71 sp.f77 sp.f14 sp.f80 sp.f81 p2 sp.s2 z2P z u1 y7 y9 vz8
   have vq9:_b6 [{ lo:=aC 0,hi:=sp.f13,sl:=1,off:=aC 0 }] k 0 p1 (fun j=>(j:ℤ)):=fun j hj =>
     ⟨{ lo:=aC 0,hi:=sp.f13,sl:=1,off:=aC 0 },by simp,by simp[_A3.f28],by simp[_A3.f28],by dsimp only;rw[r];omega,by simp[_A3.f28]⟩
   have vz3:_b6 [{ lo:=aC 0,hi:=sp.f13,sl:=-1,off:=Mm2 }] k 0 p1 (fun j=>((M-2 - j:ℕ):ℤ)):=fun j hj =>
     ⟨{ lo:=aC 0,hi:=sp.f13,sl:=-1,off:=Mm2 },by simp,by simp[_A3.f28],by simp[_A3.f28],by dsimp only;rw[r];omega,by dsimp only;rw[u5];omega⟩
   have vz6:_b6 [{ lo:=aC 0,hi:=sp.f14,sl:=1,off:=sp.f13 }] k 0 p2 (fun j=>((p1+j:ℕ):ℤ)):=fun j hj =>
     ⟨{ lo:=aC 0,hi:=sp.f14,sl:=1,off:=sp.f13 },by simp,by simp[_A3.f28],by simp[_A3.f28],by dsimp only;rw[z];omega,by dsimp only;rw[r];omega⟩
   have vz1:_b6 [{ lo:=aC 0,hi:=sp.f14,sl:=-1,off:=_g Mm2 sp.f13 }] k 0 p2 (fun j=>((M-2 - (p1+j):ℕ):ℤ)):=fun j hj =>
     ⟨{ lo:=aC 0,hi:=sp.f14,sl:=-1,off:=_g Mm2 sp.f13 },by simp,by simp[_A3.f28],by simp[_A3.f28],by dsimp only;rw[z];omega,by dsimp only;rw[_A3.f30,u5,r];omega⟩
   have k1:∀ (kd:Fin 13) (s:_SP) (j:ℕ) (val:ℤ),(kd,s) ∈ tpcs ->
       0<=s.lo.eval k 0->(s.lo.eval k 0).toNat<=j->j < (s.hi.eval k 0).toNat->val=s.sl*(j:ℤ)+s.off.eval k 0 ->
       ∃ x:Fin e.length,(e[x]).1=kd∧(e[x]).2.lo<=j∧j < (e[x]).2.hi ∧
         val=(e[x]).2.sl*(j:ℤ)+(e[x]).2.off:=fun kd s j val vy9 h0 vy3 vu0 hev=>by
     rcases List.mem_iff_getElem.mp vy9 with ⟨i,vq2,k7⟩;have hbn:=w2 (kd,s) vy9;have k4:=_SP.normSingleton_eval hbn.1 hbn.2.1 vy3 vu0
     exact ⟨⟨i,by simp[e,vq2]⟩,by simp[e,k7],by simp[e,k7,_SP.f35,k4.2.1,vy3],
       by simp[e,k7,_SP.f35,k4.2.2,vu0],by simp only[e,List.getElem_map,_G,k7,_SP.f35];rw[hev,k4.1]⟩
   intro v;have j8:=v.1.2;have k0:=v.2.2;simp only[ks',_LA,_LS,_LR] at j8;have hnv:(next v).2.1=if v.2.1+1 < ks'[v.1] then v.2.1+1 else 0:=_f2 _ v.2
   by_cases h0:v.1.1=0
   . have hL:=p3 v.1 h0;simp only[_G] at k0 hL
     have hg:∀ w:Vert ks',w.1=v.1->g w=if sp.f51 then (if w.2.1=0 then L_H else if w.2.1=1 then L_H+3 else L_H+1)
         else (if w.2.1=0 then L_H+2 else if w.2.1=1 then L_H-1 else L_H+1):=fun w hw=>by
       dsimp only[g];rw[_IP (by have:=_CA Fin.val hw;omega)]
     have w8:=hg v rfl;have w7:=hg (next v) rfl;have w9:(next v).2.1=(v.2.1+1)%3:=(by rw[hnv];simp only[_G];split_ifs<;>omega)
     have q9:∀ (kd:Fin 13) (d:ℤ),kd.1=10+v.2.1->(kd,⟨aC 0,aC 1,0,aC d⟩) ∈ tpcs->((g (next v):ℤ)-g v)=d ->
         ∃ (x:Fin e.length) (j':ℕ),(e[x]).2.lo<=j'∧j' < (e[x]).2.hi ∧
           ((g (next v):ℤ)-g v)=(e[x]).2.sl*(j':ℤ)+(e[x]).2.off ∧
           (v.1.1=0->(e[x]).1.1=10+v.2.1∧j'=0) ∧
           (v.1.1≠0->v.1.1-1 < p1->(e[x]).1.1=v.2.1∧j'=v.1.1-1) ∧
           (v.1.1≠0->¬ v.1.1-1 < p1->(e[x]).1.1=5+v.2.1∧j'=v.1.1-1 - p1):=fun kd d hkd hm hd=>by
       rcases k1 kd ⟨aC 0,aC 1,0,aC d⟩ 0 ((g (next v):ℤ)-g v) hm (by simp[_A3.f28]) (by simp[_A3.f28]) (by simp[_A3.f28]) (by simp[_A3.f28,hd]) with ⟨x,hk',h1,h2,hv'⟩;exact ⟨x,0,h1,h2,hv',fun _=>⟨by rw[hk',hkd],rfl⟩,fun hc=>absurd h0 hc,fun hc=>absurd h0 hc⟩
     rcases (show v.2.1=0∨v.2.1=1∨v.2.1=2 by omega) with vp | vp | vp <;>
       rcases Bool.eq_false_or_eq_true sp.f51 with v3 | v3
     . exact q9 10 3 (by simp[vp]) (by rw[<- y];simp[v3]) (by simp[w8,w7,vp,w9,v3])
     . exact q9 10 (-3) (by simp[vp]) (by rw[<- y];simp[v3]) (by simp[w8,w7,vp,w9,v3];omega)
     . exact q9 11 (-2) (by simp[vp]) (by rw[<- y];simp[v3]) (by simp[w8,w7,vp,w9,v3])
     . exact q9 11 2 (by simp[vp]) (by rw[<- y];simp[v3]) (by simp[w8,w7,vp,w9,v3];omega)
     . exact q9 12 (-1) (by simp[vp]) (by rw[<- y];simp[v3]) (by simp[w8,w7,vp,w9,v3])
     . exact q9 12 1 (by simp[vp]) (by rw[<- y];simp[v3]) (by simp[w8,w7,vp,w9,v3])
   . have hL:=k9 v.1 h0;simp only[_G] at k0 hL;have w9:(next v).2.1=(v.2.1+1)%5:=(by rw[hnv];simp only[_G];split_ifs<;>omega)
     by_cases hp:v.1.1-1 < p1
     . let j:=v.1.1-1
       have hg:∀ w:Vert ks',w.1=v.1->g w=if w.2.1=0 then j else if w.2.1=1 then M-2 - j
           else if w.2.1=2 then x1 j else if w.2.1=3 then y1 j else z1 j:=fun w hw=>by
         have hw1:=_CA Fin.val hw;dsimp only[g];rw[_IN (by omega),hw1];split_ifs<;>rfl
       have w8:=hg v rfl;have w7:=hg (next v) rfl
       have q3:∀ (kd:Fin 13) (j5:List _SP) (f:ℕ->ℤ),kd.1=v.2.1 ->
           (∀ s ∈ j5,(kd,s) ∈ tpcs)->_b6 j5 k 0 p1 f->((g (next v):ℤ)-g v)=f j ->
           ∃ (x:Fin e.length) (j':ℕ),(e[x]).2.lo<=j'∧j' < (e[x]).2.hi ∧
             ((g (next v):ℤ)-g v)=(e[x]).2.sl*(j':ℤ)+(e[x]).2.off ∧
             (v.1.1=0->(e[x]).1.1=10+v.2.1∧j'=0) ∧
             (v.1.1≠0->v.1.1-1 < p1->(e[x]).1.1=v.2.1∧j'=v.1.1-1) ∧
             (v.1.1≠0->¬ v.1.1-1 < p1->(e[x]).1.1=5+v.2.1∧j'=v.1.1-1 - p1):=fun kd j5 f hkd p9 z3 hfv=>by
         rcases z3 j hp with ⟨s,hsm,hs0,hsl,hsh,p8⟩;rcases k1 kd s j _ (p9 s hsm) hs0 hsl hsh (hfv.trans p8) with ⟨x,hk',h1,h2,hv'⟩;exact ⟨x,j,h1,h2,hv',fun hc=>absurd hc h0,fun _ _=>⟨by rw[hk',hkd],rfl⟩,fun _ hc=>absurd hp hc⟩
       rcases (show v.2.1=0∨v.2.1=1∨v.2.1=2∨v.2.1=3∨v.2.1=4 by omega) with vp | vp | vp | vp | vp
       . exact q3 0 [⟨aC 0,sp.f13,-2,Mm2⟩] (fun i=>-2*(i:ℤ)+((M-2:ℕ):ℤ)) (by simp[vp]) (fun s hs=>by rw[<- y];simp at hs;subst hs;simp[Mm2])
           (fun i hi=>⟨⟨aC 0,sp.f13,-2,Mm2⟩,by simp,by simp[_A3.f28],by simp[_A3.f28],by dsimp only;rw[r];omega,by dsimp only;rw[u5]⟩)
           (by simp[w8,w7,vp,w9];omega)
       . exact q3 1 d1 _ (by simp[vp]) (fun s hs=>by rw[<- y];simp[_MM.mpr ⟨s,hs,rfl⟩]) (_a2 hq hq hk u8 u9 vy1 vz3 hd1) (by simp[w8,w7,vp,w9,x1])
       . exact q3 2 d2 _ (by simp[vp]) (fun s hs=>by rw[<- y];simp[_MM.mpr ⟨s,hs,rfl⟩]) (_a2 hq hq hk u8 u9 vu4 vy1 hd2) (by simp[w8,w7,vp,w9,x1,y1])
       . exact q3 3 d3 _ (by simp[vp]) (fun s hs=>by rw[<- y];simp[_MM.mpr ⟨s,hs,rfl⟩]) (_a2 hq hq hk u8 u9 vu1 vu4 hd3) (by simp[w8,w7,vp,w9,y1,z1])
       . exact q3 4 d4 _ (by simp[vp]) (fun s hs=>by rw[<- y];simp[_MM.mpr ⟨s,hs,rfl⟩]) (_a2 hq hq hk u8 u9 vq9 vu1 hd4) (by simp[w8,w7,vp,w9,z1])
     . let j:=v.1.1-1 - p1;have hj:j < p2:=(by omega)
       have hg:∀ w:Vert ks',w.1=v.1->g w=if w.2.1=0 then p1+j else if w.2.1=1 then M-2 - (p1+j)
           else if w.2.1=2 then x2 j else if w.2.1=3 then y2 j else z2 j:=fun w hw=>by
         have hw1:=_CA Fin.val hw;have he:p1+j=v.1.1-1:=(by omega);dsimp only[g];rw[_IN (by omega),hw1];split_ifs<;>first | exact he.symm | (rw[he]) | rfl
       have w8:=hg v rfl;have w7:=hg (next v) rfl
       have q3:∀ (kd:Fin 13) (j5:List _SP) (f:ℕ->ℤ),kd.1=5+v.2.1 ->
           (∀ s ∈ j5,(kd,s) ∈ tpcs)->_b6 j5 k 0 p2 f->((g (next v):ℤ)-g v)=f j ->
           ∃ (x:Fin e.length) (j':ℕ),(e[x]).2.lo<=j'∧j' < (e[x]).2.hi ∧
             ((g (next v):ℤ)-g v)=(e[x]).2.sl*(j':ℤ)+(e[x]).2.off ∧
             (v.1.1=0->(e[x]).1.1=10+v.2.1∧j'=0) ∧
             (v.1.1≠0->v.1.1-1 < p1->(e[x]).1.1=v.2.1∧j'=v.1.1-1) ∧
             (v.1.1≠0->¬ v.1.1-1 < p1->(e[x]).1.1=5+v.2.1∧j'=v.1.1-1 - p1):=fun kd j5 f hkd p9 z3 hfv=>by
         rcases z3 j hj with ⟨s,hsm,hs0,hsl,hsh,p8⟩;rcases k1 kd s j _ (p9 s hsm) hs0 hsl hsh (hfv.trans p8) with ⟨x,hk',h1,h2,hv'⟩;exact ⟨x,j,h1,h2,hv',fun hc=>absurd hc h0,fun _ hc=>absurd hc hp,fun _ _=>⟨by rw[hk',hkd],rfl⟩⟩
       rcases (show v.2.1=0∨v.2.1=1∨v.2.1=2∨v.2.1=3∨v.2.1=4 by omega) with vp | vp | vp | vp | vp
       . exact q3 5 [⟨aC 0,sp.f14,-2,_g Mm2 (aSc 2 sp.f13)⟩] (fun i=>-2*(i:ℤ)+(((M-2:ℕ):ℤ)-2*(p1:ℤ))) (by simp[vp]) (fun s hs=>by rw[<- y];simp at hs;subst hs;simp[Mm2])
           (fun i hi=>⟨⟨aC 0,sp.f14,-2,_g Mm2 (aSc 2 sp.f13)⟩,by simp,by simp[_A3.f28],by simp[_A3.f28],by dsimp only;rw[z];omega,by dsimp only;rw[_A3.f30,u5,_A3.f32,r]⟩)
           (by simp[w8,w7,vp,w9];omega)
       . exact q3 6 d6 _ (by simp[vp]) (fun s hs=>by rw[<- y];simp[_MM.mpr ⟨s,hs,rfl⟩]) (_a2 hq hq hk u8 u9 vu5 vz1 hd6) (by simp[w8,w7,vp,w9,x2])
       . exact q3 7 d7 _ (by simp[vp]) (fun s hs=>by rw[<- y];simp[_MM.mpr ⟨s,hs,rfl⟩]) (_a2 hq hq hk u8 u9 vu8 vu5 hd7) (by simp[w8,w7,vp,w9,x2,y2])
       . exact q3 8 d8 _ (by simp[vp]) (fun s hs=>by rw[<- y];simp[_MM.mpr ⟨s,hs,rfl⟩]) (_a2 hq hq hk u8 u9 vy2 vu8 hd8) (by simp[w8,w7,vp,w9,y2,z2])
       . exact q3 9 d9 _ (by simp[vp]) (fun s hs=>by rw[<- y];simp[_MM.mpr ⟨s,hs,rfl⟩]) (_a2 hq hq hk u8 u9 vz6 vy2 hd9) (by simp[w8,w7,vp,w9,z2])
 let vw9:Vert ks'->Fin ks'.sum:=fun v=>⟨g v,by rw[hsum'];exact u6 v⟩
 let f':Vert ks' ≃ Fin ks'.sum :=
   Equiv.ofBijective vw9 ((Fintype.bijective_iff_injective_and_card vw9).mpr
     ⟨fun _ _ h=>j3 (_CA Fin.val h),by rw[_d2,Fintype.card_fin]⟩)
 refine ⟨fun _=>by simp,f',?_,fun i=>⟨?_,?_⟩⟩
 . intro w5 w6 vq5;rcases z7 w5 with ⟨vv0,j1,vu9,vu7,vq3,vu3,vv6,vv1⟩;rcases z7 w6 with ⟨vy8,j2,vy0,vy7,vq4,vw8,vw2,vw0⟩;have vq1:(e[vv0]).2.sl*(j1:ℤ)+(e[vv0]).2.off=(e[vy8]).2.sl*(j2:ℤ)+(e[vy8]).2.off:=(by rw[<- vq3,<- vq4];exact vq5);have vv4:=_a5 y8 ⟨j1,vu9,vu7,rfl⟩ ⟨j2,vy0,vy7,vq1⟩;subst vv4;rcases _MM.mp (_GM vv0.2) with ⟨tp,p5,vq8⟩;have hj_eq:=_AP2.index_eq_of_eval_eq (by simp only[_G];rw[<- _CA Prod.snd vq8];exact (w2 tp p5).2.2.1) vu9 vu7 vy0 vy7 vq1
   have vu6:∀ v:Vert ks',v.2.1 < 5:=fun v=>by
     have k0:=v.2.2;by_cases h0:v.1.1=0
     . have:=p3 v.1 h0;simp only[_G] at k0 this;omega
     . have:=k9 v.1 h0;simp only[_G] at k0 this;omega
   have:=vu6 w5;have:=vu6 w6
   by_cases y4:w5.1.1=0<;>by_cases y3:w6.1.1=0
   . have:=vu3 y4;have:=vw8 y3;exact _d9 (by omega) (by omega)
   . have:=vu3 y4;by_cases j7:w6.1.1-1 < p1;have:=vw2 y3 j7;omega;have:=vw0 y3 j7;omega
   . have:=vw8 y3;by_cases k2:w5.1.1-1 < p1;have:=vv6 y4 k2;omega;have:=vv1 y4 k2;omega
   . by_cases k2:w5.1.1-1 < p1<;>by_cases j7:w6.1.1-1 < p1
     . have:=vv6 y4 k2;have:=vw2 y3 j7;exact _d9 (by omega) (by omega)
     . have:=vv6 y4 k2;have:=vw0 y3 j7;omega
     . have:=vv1 y4 k2;have:=vw2 y3 j7;omega
     . have:=vv1 y4 k2;have:=vw0 y3 j7;exact _d9 (by omega) (by omega)
 . change g _=i.1;dsimp only[g];simp
 . change g _=ks'.sum-2 - i.1;rw[hsum'];dsimp only[g];simp
def toF3':ℕ->Fin 3 | 0=>⟨0,by decide⟩ | 1=>⟨1,by decide⟩ | _=>⟨2,by decide⟩
def toF4':ℕ->Fin 4 | 0=>⟨0,by decide⟩ | 1=>⟨1,by decide⟩ | 2=>⟨2,by decide⟩ | _=>⟨3,by decide⟩
def _h6 (c o l v u g f b n t e q hs:ℕ) (y:Bool)
   (r1 w r2 r:ℤ) (s1 s2:ℕ) (m1e:Bool) (x:ℤ):_S1 :=
 { f66:=⟨c%6,Nat.mod_lt _ (by decide)⟩,f67:=⟨o%6,Nat.mod_lt _ (by decide)⟩,f68:=⟨l%6,Nat.mod_lt _ (by decide)⟩,
   f69:=⟨v%6,Nat.mod_lt _ (by decide)⟩,f70:=⟨u%6,Nat.mod_lt _ (by decide)⟩,f71:=⟨g%6,Nat.mod_lt _ (by decide)⟩,
   f72:=toF3' f,f73:=toF3' b,f74:=toF3' n,f75:=toF3' t,f76:=toF3' e,f77:=toF3' q,
   hs:=hs,f51:=y,r1:=r1,f82:=w,r2:=r2,f83:=r,
   f78:=(r1%6).toNat,f79:=(r1%12).toNat,f80:=(r2%6).toNat,f81:=(r2%12).toNat,
   s1:=toF4' s1,s2:=toF4' s2,m1e:=m1e,f37:=x }
def regA1SwapSpecs:List _S1:=[_h6 0 1 5 3 2 4 0 2 1 0 2 1 3 true 1 6 (-1) 6 0 2 false 2,_h6 0 1 5 2 4 3 0 2 1 0 2 1 4 true 0 6 1 6 0 0 false 2,_h6 0 1 5 3 2 4 0 2 1 0 2 1 2 true 1 6 1 6 1 0 false 2,_h6 0 1 5 2 4 3 0 2 1 0 2 1 1 false (-1) 6 4 6 1 1 false 2,_h6 0 4 5 1 3 2 0 2 1 2 0 1 3 true 0 12 4 24 0 1 false 1,_h6 0 4 5 1 3 2 0 2 1 2 0 1 3 true 5 12 11 24 0 1 false 1,_h6 0 4 5 1 3 2 0 2 1 2 0 1 3 true 10 12 18 24 1 1 false 1,_h6 0 1 5 2 4 3 0 2 1 0 2 1 4 true (-1) 6 6 6 3 0 false 2,_h6 0 1 5 3 2 4 0 2 1 0 2 1 4 false 1 6 5 6 0 1 false 2,_h6 0 1 5 2 4 3 0 2 1 0 2 1 4 true 1 6 6 6 3 0 false 2,_h6 0 4 5 1 3 2 0 2 1 2 0 1 3 true 1 12 7 24 1 1 false 1,_h6 0 4 5 1 3 2 0 2 1 2 0 1 3 true 7 12 13 24 1 1 false 1,_h6 0 4 5 1 3 2 0 2 1 2 0 1 3 true 10 12 22 24 0 1 false 1,_h6 0 1 5 3 2 4 0 2 1 0 2 1 4 false 4 6 5 6 0 1 false 2,_h6 0 1 5 3 2 4 0 2 1 0 2 1 4 false 5 6 5 6 0 1 false 2,_h6 0 1 5 2 4 3 0 2 1 0 2 1 4 true 5 6 6 6 3 0 false 2]
def _b3 (c:List _S1):Bool :=
 (List.range 36).all fun b =>
  let e:ℤ:=if b < 24||b==28||b==32 then ((36+b:ℕ):ℤ) else (b:ℤ)
  c.any fun sp =>
   let f:=sp.r1+sp.r2;let r1:=sp.f82+sp.f83
   decide (0 < r1)&&decide ((36:ℤ)%r1=0) &&
   decide (((b:ℤ)-f)%r1=0) &&
   decide (sp.f37*r1<=e-f)
def regA1SwapSpecs_d:PLift (regA1SwapSpecs.all _q=true):=⟨by decide +kernel⟩
def regA1SwapFrom24_d:PLift (_b3 regA1SwapSpecs=true):=⟨by decide +kernel⟩
lemma _f0:regA1SwapSpecs.all _q=true:=regA1SwapSpecs_d.down
lemma _e6:_b3 regA1SwapSpecs=true:=regA1SwapFrom24_d.down
theorem main_proof:OMA.R_arxiv_1908_11300_R2.H2:=by
 intro b w h24 h28 h32;rw[<- _a7];have n:=_e6;simp only[_b3,_AL,List.any_eq_true] at n;rcases n (b.length%36) (_MR.mpr (Nat.mod_lt _ (by omega))) with ⟨sp,t,u⟩;simp only[_A,_D] at u;rcases u with ⟨⟨⟨hr1_pos,e⟩,c⟩,q⟩;have v:=_AL.mp _f0 sp t;let f:=sp.r1+sp.r2;let r1:=sp.f82+sp.f83
 have l:r1 ∣ ((b.length:ℤ)-f):=by
  have h1:(b.length:ℤ)-f=36*((b.length/36:ℕ):ℤ)+((b.length%36:ℕ):ℤ)-f:=(by omega);rw[h1];rcases _DZ e with ⟨q1,y⟩;rcases _DZ c with ⟨q2,z⟩;refine ⟨q1*((b.length/36:ℕ):ℤ)+q2,?_⟩
  have:36*((b.length/36:ℕ):ℤ)+((b.length%36:ℕ):ℤ)-f =
     36*((b.length/36:ℕ):ℤ)+(((b.length%36:ℕ):ℤ)-f):=by ring
  rw[this,y,z];ring
 let k:ℤ:=((b.length:ℤ)-f)/r1;have o:r1*k=(b.length:ℤ)-f:=Int.mul_ediv_cancel' l
 have hminR:(if (b.length%36 < 24||(b.length%36==28)||(b.length%36==32))=true
    then ((36+b.length%36:ℕ):ℤ) else ((b.length%36:ℕ):ℤ))<=(b.length:ℤ):=by
  by_cases g:(b.length%36 < 24||(b.length%36==28)||(b.length%36==32))=true
  . rw[_IP g];simp only[_O,_D,_BE] at g;rcases g with (h1 | h2) | h3<;>omega
  . rw[_IN g];omega
 have r:sp.f37<=k:=by
  have:sp.f37*r1<=r1*k:=by dsimp only[f,r1] at o q ⊢;linarith
  nlinarith
 have hU:=_a8 sp k r v
 have x:(sp.f13.eval k 0+sp.f14.eval k 0).toNat=b.length:=by
  simp only[_S1.f13,_S1.f14,_A3.eval,mul_zero,add_zero]
  have:sp.r1+sp.f82*k+(sp.r2+sp.f83*k)=f+r1*k:=by dsimp only[f,r1];ring
  rw[this,o];omega
 rw[x] at hU;simpa using _g5 w hU
end HertzPicouleau

theorem OMA.solution : OMA.R_arxiv_1908_11300_R2.H2 := HertzPicouleau.main_proof
