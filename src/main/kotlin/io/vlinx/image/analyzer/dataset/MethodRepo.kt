package io.vlinx.image.analyzer.dataset

import io.vlinx.image.analyzer.model.Method
import org.hibernate.SessionFactory
import org.hibernate.cfg.Configuration


/**
 * @author:  vlinx (vlinx@vlinx.io)
 * @date:    2024/7/26
 */

object MethodRepo {

    private val sessionFactory: SessionFactory = Configuration().configure().buildSessionFactory()

    fun getMethodById(id: Int): Method? {
        val session = sessionFactory.openSession()

        session.use {
            val method = session.get(Method::class.java, id)
            return method
        }
    }

    fun saveMethod(method: Method) {

        val session = sessionFactory.openSession()

        // 一定要这么用，不然异常的时候连接还保持的，没有被关闭
        session.use {
            session.beginTransaction()
            session.saveOrUpdate(method)
            session.transaction.commit()
        }

    }

    fun getMethodsPage(page: Int, pageSize: Int): List<Method> {
        val session = sessionFactory.openSession()

        session.use {
            val query = session.createQuery("FROM Method order by id", Method::class.java)
            query.firstResult = page * pageSize
            query.maxResults = pageSize
            return query.list()
        }
    }

    fun getMethodsCount(): Long {
        val session = sessionFactory.openSession()

        session.use {
            val query = session.createQuery("SELECT count(*) FROM Method")
            return query.uniqueResult() as Long
        }
    }

    fun getMethods(): List<Method> {
        val session = sessionFactory.openSession()

        session.use {
            val query = session.createQuery("FROM Method order by id", Method::class.java)
            return query.list()
        }
    }
}