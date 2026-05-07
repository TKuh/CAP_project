# SPDX-License-Identifier: GPL-2.0-or-later
# GroupRepresentationsForCAP: Skeletal category of group representations for CAP
#
# Declarations
#

#! @Chapter Skeletal Group Representations

#! @BeginChunk SubcategoryOfSkeletalCategoryOfGroupRepresentationsOfSparseProductOfKroneckerComonoids

# TODO: Copy and adjust the introduction from SparseProductOfCartesianCategory

#! @EndChunk

####################################
##
#! @Section GAP Categories
##
####################################

#! @Description
#!  The &GAP; category of skeletal categories of group representations.
#! @Arguments object
#! @Returns true or false
DeclareCategory( "IsSubcategoryOfSkeletalGroupRepresentationsOfSparseProductOfKroneckerComonoids",
                 IsCapCategory );

#! @Description
#!  The &GAP; category of objects in a skeletal category of group representations.
#! @Arguments object
#! @Returns true or false
DeclareCategory( "IsObjectInSubcategoryOfSkeletalGroupRepresentationsOfSparseProductOfKroneckerComonoids",
                 IsCapCategoryObject );

#! @Description
#!  The &GAP; category of morphisms in a skeletal category of group representations.
#! @Arguments object
#! @Returns true or false
DeclareCategory( "IsMorphismInSubcategoryOfSkeletalGroupRepresentationsOfSparseProductOfKroneckerComonoids",
                 IsCapCategoryMorphism );

####################################
##
#! @Section Constructors
##
####################################

#! @Description
#! @Arguments category
#! @Returns a category
DeclareOperation( "SubcategoryOfSkeletalCategoryOfGroupRepresentationsOfSparseProductOfKroneckerComonoids",
                  [ IsList ] );

if false then
#! @Description
#!  The input is a category
#!  <A>C</A><C> := SubcategoryOfSkeletalCategoryOfGroupRepresentationsOfSparseProductOfKroneckerComonoids(</C> $G, F$ <C>)</C> and
#!  a triple consisting of
#!    * an integer $0 \leq i \leq |\mathrm{Irr}(G)|$,
#!    * a list $l_1$ of strictly increasing integers with $\texttt{Length}(l_1) = i$,
#!    * a list $l_2$ of integers with $\texttt{Length}(l_2) = i$.
#! @Arguments C, list
#! @Returns an object
DeclareOperation( "ObjectConstructor", [ IsSubcategoryOfSkeletalGroupRepresentationsOfSparseProductOfKroneckerComonoids, IsList ] );
fi;

if false then
#! @Description
#!  The input is a category
#!  <A>C</A><C> := SubcategoryOfSkeletalCategoryOfGroupRepresentationsOfSparseProductOfKroneckerComonoids(</C> $G, F$ <C>)</C>,
#!  a source object <A>S</A>,
#!  a triple consisting of
#!    * an integer $0 \leq i \leq |\mathrm{Irr}(G)|$,
#!    * a list $l_1$ of strictly increasing integers with $\texttt{Length}(l_1) = i$,
#!    * a list $l_2$ of Homalg matrices with $\texttt{Length}(l_2) = i$,
#!  and a target object <A>T</A>.
#! @Arguments C, S, list, T
#! @Returns an morphism
DeclareOperation( "MorphismConstructor", [ IsSubcategoryOfSkeletalGroupRepresentationsOfSparseProductOfKroneckerComonoids, IsList ] );
fi;

####################################
##
#! @Section Attributes
##
####################################

#! @Description
#!  Return the number of irreducible characters of the group $G$.
#! @Arguments a CAP category
#! @Returns an integer
DeclareAttribute( "NrIrreducibleCharacters", IsSubcategoryOfSkeletalGroupRepresentationsOfSparseProductOfKroneckerComonoids );

CapJitAddTypeSignature( "NrIrreducibleCharacters", [ IsSubcategoryOfSkeletalGroupRepresentationsOfSparseProductOfKroneckerComonoids ], IsBigInt );

#! @Description
#!  Return the list of irreducible characters of $G$.
#! @Arguments C
#! @Returns list of irreducible characters
DeclareAttribute( "UnderlyingIrreducibleCharacters", IsSubcategoryOfSkeletalGroupRepresentationsOfSparseProductOfKroneckerComonoids );

CapJitAddTypeSignature( "UnderlyingIrreducibleCharacters", [ IsSubcategoryOfSkeletalGroupRepresentationsOfSparseProductOfKroneckerComonoids ],
  function ( input_types )
    
    return CapJitDataTypeOfListOf( IsIrreducibleCharacter );
    
end );

#! @Description
#!  TODO
#! @Arguments
#! @Returns TODO
DeclareAttribute( "UnderlyingProductCategoryOfPermutationCategory",
                   IsSubcategoryOfSkeletalGroupRepresentationsOfSparseProductOfKroneckerComonoids );

#! @Description
#!  TODO
#! @Arguments
#! @Returns TODO
DeclareAttribute( "IsomorphismFromCoreToProductCategoryOfPermutationCategory",
                   IsSubcategoryOfSkeletalGroupRepresentationsOfSparseProductOfKroneckerComonoids );

#! @Description
#!  The argument is an object in a category $C = \bigoplus_{i \leq |\mathrm{Irr}(G)|} \mathrm{Rows}_k$.
#!  It returns a list of pairs of the format $[ [ r_i, \chi_i ], \dots, [ r_j, \chi_j ] ]$
#!  representing a direct sum $r_i \oplus \dots \oplus r_j in C$ where
#!  * $r_i, ..., r_j$ are non-negative integers representing the ranks of vectorspace objects of the $\mathrm{Rows}_k$ and
#!  * $chi_i, \dots, chi_j$ are the indices of irreducible characters of $G$.
#! @Arguments object
#! @Returns a list
DeclareAttribute( "TripleOfNrSupportListOfSupportListOfNumberElements", IsObjectInSubcategoryOfSkeletalGroupRepresentationsOfSparseProductOfKroneckerComonoids );

CapJitAddTypeSignature( "TripleOfNrSupportListOfSupportListOfNumberElements", [ IsObjectInSubcategoryOfSkeletalGroupRepresentationsOfSparseProductOfKroneckerComonoids ],
  function ( input_types )
    
    Assert( 0, IsSubcategoryOfSkeletalGroupRepresentationsOfSparseProductOfKroneckerComonoids( input_types[1].category ) );
    
    return CapJitDataTypeOfNTupleOf( 3,
            IsBigInt,
            CapJitDataTypeOfListOf( IsBigInt ),
            CapJitDataTypeOfListOf( IsBigInt ) );
            
end );

#! @Description
#!  The argument is a morphism in a category $C = \bigoplus_{i \leq |\mathrm{Irr}(G)|} \mathrm{Rows}_k$.
#!  It returns a list of pairs of the format $[ [ m_i, \chi_i ], \dots, [ m_j, \chi_j ] ]$ where
#!  * $m_i, ..., m_j$ are matrices over $k$ and
#!  * $chi_i, \dots, chi_j$ are the indices of irreducible characters of $G$.
#! @Arguments object
#! @Returns a list
DeclareAttribute( "TripleOfNrSupportListOfSupportListOfNrBlockColumnsAndListOfBlockColumns", IsMorphismInSubcategoryOfSkeletalGroupRepresentationsOfSparseProductOfKroneckerComonoids );

CapJitAddTypeSignature( "TripleOfNrSupportListOfSupportListOfNrBlockColumnsAndListOfBlockColumns", [ IsMorphismInSubcategoryOfSkeletalGroupRepresentationsOfSparseProductOfKroneckerComonoids ],
  function ( input_types )
    
    Assert( 0, IsSubcategoryOfSkeletalGroupRepresentationsOfSparseProductOfKroneckerComonoids( input_types[1].category ) );
    
    return CapJitDataTypeOfNTupleOf( 3,
            IsBigInt,
            CapJitDataTypeOfListOf( IsBigInt ),
            CapJitDataTypeOfListOf(
                CapJitDataTypeOfNTupleOf( 2,
                    IsBigInt,
                    CapJitDataTypeOfListOf(
                        CapJitDataTypeOfNTupleOf( 2,
                            IsBigInt,
                            IsBigInt ) ) ) ) );
                            
end );

#! @Description
#!  Given an object
#!  with datum $[ n, l_1, l_2 ]$, return the integer $n$.
#! @Arguments object
#! @Returns an integer
DeclareAttribute( "NrSupport", IsObjectInSubcategoryOfSkeletalGroupRepresentationsOfSparseProductOfKroneckerComonoids );

CapJitAddTypeSignature( "NrSupport", [ IsObjectInSubcategoryOfSkeletalGroupRepresentationsOfSparseProductOfKroneckerComonoids ], IsBigInt );

#! @Description
#!  Given a morphism
#!  with datum $[ n, l_1, l_2 ]$, return the integer $n$.
#! @Arguments morphism
#! @Returns an integer
DeclareAttribute( "NrSupport", IsMorphismInSubcategoryOfSkeletalGroupRepresentationsOfSparseProductOfKroneckerComonoids );

CapJitAddTypeSignature( "NrSupport", [ IsMorphismInSubcategoryOfSkeletalGroupRepresentationsOfSparseProductOfKroneckerComonoids ], IsBigInt );

#! @Description
#!  For an object with datum $[ n, l_1, l_2 ]$,
#!  return the list of integers $l_1$.
#! @Arguments object
#! @Returns a list of integers
DeclareAttribute( "Support", IsObjectInSubcategoryOfSkeletalGroupRepresentationsOfSparseProductOfKroneckerComonoids );

CapJitAddTypeSignature( "Support", [ IsObjectInSubcategoryOfSkeletalGroupRepresentationsOfSparseProductOfKroneckerComonoids ],
  function ( input_types )
    
    Assert( 0, IsSubcategoryOfSkeletalGroupRepresentationsOfSparseProductOfKroneckerComonoids( input_types[1].category ) );
    
    return CapJitDataTypeOfListOf( IsBigInt );
    
end );

#! @Description
#!  For a morphism with datum $[ n, l_1, l_2 ]$,
#!  return the list of integers $l_1$.
#! @Arguments morphism
#! @Returns a list of integers
DeclareAttribute( "Support", IsMorphismInSubcategoryOfSkeletalGroupRepresentationsOfSparseProductOfKroneckerComonoids );

CapJitAddTypeSignature( "Support", [ IsMorphismInSubcategoryOfSkeletalGroupRepresentationsOfSparseProductOfKroneckerComonoids ],
  function ( input_types )
    
    Assert( 0, IsSubcategoryOfSkeletalGroupRepresentationsOfSparseProductOfKroneckerComonoids( input_types[1].category ) );
    
    return CapJitDataTypeOfListOf( IsBigInt );
    
end );

#! @Description
#!  Given an object with datum $[ n, l_1, l_2 ]$,
#!  return the list of integers $l_2$.
#! @Arguments object
#! @Returns a list of integers
DeclareAttribute( "Components", IsObjectInSubcategoryOfSkeletalGroupRepresentationsOfSparseProductOfKroneckerComonoids );

CapJitAddTypeSignature( "Components", [ IsObjectInSubcategoryOfSkeletalGroupRepresentationsOfSparseProductOfKroneckerComonoids ],
  function ( input_types )
    
    Assert( 0, IsSubcategoryOfSkeletalGroupRepresentationsOfSparseProductOfKroneckerComonoids( input_types[1].category ) );
    
    return CapJitDataTypeOfListOf( IsBigInt );
    
end );

#! @Description
#!  Given a morphism with datum $[ n, l_1, l_2 ]$,
#!  return the list of Homalg matrices $l_2$.
#! @Arguments morphism
#! @Returns a list of Homalg matrices
DeclareAttribute( "Components", IsMorphismInSubcategoryOfSkeletalGroupRepresentationsOfSparseProductOfKroneckerComonoids );

CapJitAddTypeSignature( "Components", [ IsMorphismInSubcategoryOfSkeletalGroupRepresentationsOfSparseProductOfKroneckerComonoids ],
  function ( input_types )
    
    Assert( 0, IsSubcategoryOfSkeletalGroupRepresentationsOfSparseProductOfKroneckerComonoids( input_types[1].category ) );
    
    return CapJitDataTypeOfListOf(
                CapJitDataTypeOfNTupleOf( 2,
                    IsBigInt,
                    CapJitDataTypeOfListOf(
                        CapJitDataTypeOfNTupleOf( 2,
                            IsBigInt,
                            IsBigInt ) ) ) );
                            
end );

DeclareAttribute( "DecompositionIntoSimpleObjects",
                  IsObjectInSubcategoryOfSkeletalGroupRepresentationsOfSparseProductOfKroneckerComonoids );

####################################
##
#! @Section Operations
##
####################################

#! @Description
#!  The arguments are a category TODO
#!  and two positions of characters in <C>UnderlyingIrreducibleCharacters</C>( <A>C</A> ).
#!  It returns an object in ... triple $[ n, l_1, l_2 ]$ where
#!    1. $n = \texttt{Length}(l_1) = \texttt{Length}(l_2)$,
#!    2. $l_1$ is the support, i.e., the positions of all
#!       non-zero characters occurring in the decomposition,
#!    3. $l_2$ is the multiplicity of each irreducible character,
#!       occurring in the decomposition, as an object in the underlying category of rows.
#!  Example in S4: χ₂·χ₃ = 1χ₂⊕1χ₄,
#!                 so this function returns [ 2, [ 2, 4 ], [ RowsObject(1), RowsObject(1) ] ].
#! @Arguments a category, integer, integer
#! @Returns object
DeclareOperation( "ProductOfCharactersAsObjectInModelingProductCategory",
                  [ IsSubcategoryOfSkeletalGroupRepresentationsOfSparseProductOfKroneckerComonoids, IsBigInt, IsBigInt ] );

CapJitAddTypeSignature( "ProductOfCharactersAsObjectInModelingProductCategory",
                        [ IsSubcategoryOfSkeletalGroupRepresentationsOfSparseProductOfKroneckerComonoids, IsBigInt, IsBigInt ],
                        
  function ( input_types )
    local direct_product_category;
    
    direct_product_category := ModelingCategory( input_types[1].category );
    
    return CapJitDataTypeOfObjectOfCategory( direct_product_category );
    
end );

#! @Description
#!  TODO:
#!  The arguments are an object $O$ and an integer $i$.
#!  The output is the rank of the $i$'th summand of $O$.
#! @Arguments O, i
#! @Returns integer
DeclareOperation( "[]", [ IsObjectInSubcategoryOfSkeletalGroupRepresentationsOfSparseProductOfKroneckerComonoids, IsInt ] );

#! @Description
#!  TODO:
#!  The arguments are a morphism $\alpha \colon A \to B$ in a disconnected additive closure $C^\oplus$  of an object finite
#!  pre-additive category $C$ and two integers $i,j$.
#!  The output is the $i$'th morphism matrix in <C>ListOfMatrices</C>($\alpha$), i.e.,
#!  the morphism matrix for the $i$'th object of the underlying category.
#! @Arguments alpha, i, j
#! @Returns a morphism $C$
DeclareOperation( "[]", [ IsMorphismInSubcategoryOfSkeletalGroupRepresentationsOfSparseProductOfKroneckerComonoids, IsInt ] );

#! @Description
#!  Given an object in <A>C</A> $\coloneqq \bigoplus_{i=1}^n \mathrm{Rows}_R$ with
#!  datum $[ n, l_1, l_2 ]$ and an integer $1 \leq k \leq n$,
#!  If $k$ is a supporting summand, i.e., $k \in l_1$,
#!  return the integer of $l_2$ at position $\texttt{Pos}(l_2, k)$.
#!  If $k$ is not a supporting summand then return 0.
#! @Arguments object, integer
#! @Returns an integer
DeclareOperation( "Component", [ IsObjectInSubcategoryOfSkeletalGroupRepresentationsOfSparseProductOfKroneckerComonoids, IsBigInt ] );

CapJitAddTypeSignature( "Component", [ IsObjectInSubcategoryOfSkeletalGroupRepresentationsOfSparseProductOfKroneckerComonoids, IsBigInt ],
  function ( input_types )
    
    Assert( 0, IsSubcategoryOfSkeletalGroupRepresentationsOfSparseProductOfKroneckerComonoids( input_types[1].category ) );
    
    return rec( filter := IsBigInt );
    
end );

#! @Description
#!  Given a morphism $m$ in <A>C</A> $\coloneqq \bigoplus_{i=1}^n \mathrm{Rows}_R$ with
#!  datum $[ n, l_1, l_2 ]$ and an integer $1 \leq k \leq n$,
#!  If $k$ is a supporting summand, i.e., $k \in l_1$,
#!  return the Homalg matrix of $l_2$ at position $\texttt{Pos}(l_2, k)$.
#!  If $k$ is not a supporting summand then return
#!  a zero matrix of dimensions <C>Component( Source</C>( $m$ ), $k$ ) $times$ <C>Component( Target</C>( $m$ ), $k$ ) ).
#! @Arguments morphism, integer
#! @Returns a Homalg matrix
DeclareOperation( "Component", [ IsMorphismInSubcategoryOfSkeletalGroupRepresentationsOfSparseProductOfKroneckerComonoids, IsBigInt ] );

CapJitAddTypeSignature( "Component", [ IsMorphismInSubcategoryOfSkeletalGroupRepresentationsOfSparseProductOfKroneckerComonoids, IsBigInt ],
  function ( input_types )
    
    Assert( 0, IsSubcategoryOfSkeletalGroupRepresentationsOfSparseProductOfKroneckerComonoids( input_types[1].category ) );
    
    return CapJitDataTypeOfNTupleOf( 2,
                IsBigInt,
                CapJitDataTypeOfNTupleOf( 2,
                    IsBigInt,
                    IsBigInt ) );
                    
end );

#######################################
##
#! @Section Global functions
##
#######################################

